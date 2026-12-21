import Curvature.Analysis.CalderonZygmund.Setting.Multiplier
import Curvature.Measure.Affine

/-!
# Pulling Lᵖ classes through an invertible linear change

For `st:cz-b:frozen`, the change of variables is applied first to
scalar inputs and then to every ordered output component. The
reciprocal determinant factors cancel at the given exponent.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

abbrev Scalar (q : ℝ≥0∞) := Lp ℂ q (volume : Measure X)

variable (U : X ≃L[ℝ] X)

def jac := |U.toLinearEquiv.toLinearMap.det|⁻¹

theorem jac_pos : 0 < jac U := affine_factor_pos U.toLinearEquiv

theorem jac_cancel : jac U.symm * jac U = 1 := by
  unfold jac
  rw [← mul_inv,← abs_mul]
  have h := U.toLinearEquiv.det_symm_mul_det
  change _ * _ = 1 at h
  rw [show (U.symm.toLinearEquiv.toLinearMap.det * U.toLinearEquiv.toLinearMap.det) = 1 from h,
    abs_one,inv_one]

theorem volume_map : (volume : Measure X).map U = ENNReal.ofReal (jac U) • volume := by
  simpa only [add_zero] using! affine_pushforward volume U.toLinearEquiv 0

theorem quasi : Measure.QuasiMeasurePreserving U volume volume :=
  ⟨U.continuous.measurable,by rw [volume_map]; exact Measure.smul_absolutelyContinuous⟩

def scale (q : ℝ≥0∞) := ENNReal.ofReal (jac U) ^ (1/q).toReal

theorem scale_finite (q : ℝ≥0∞) : scale U q ≠ ⊤ :=
  (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top).ne

theorem scale_cancel (q : ℝ≥0∞) : scale U.symm q * scale U q = 1 := by
  rw [scale,scale,← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (jac_pos _).le,jac_cancel,ENNReal.ofReal_one,ENNReal.one_rpow]

variable {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}

theorem mem_pull {f : X → E} (hf : MemLp f q volume) : MemLp (f ∘ U) q volume := by
  have hm : MeasurableEmbedding U := U.toHomeomorph.measurableEmbedding
  rw [← hm.memLp_map_measure_iff]
  rw [volume_map]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem norm_pull (f : X → E) (q : ℝ≥0∞) :
    eLpNorm (f ∘ U) q volume = scale U q * eLpNorm f q volume := by
  have hm : MeasurableEmbedding U := U.toHomeomorph.measurableEmbedding
  rw [← hm.eLpNorm_map_measure]
  rw [volume_map,eLpNorm_smul_measure_of_ne_zero
    (ENNReal.ofReal_pos.mpr (jac_pos U)).ne',smul_eq_mul]
  rfl

variable (q) [Fact (1 ≤ q)]

private def precompose : Scalar q →ₗ[ℂ] Scalar q where
  toFun f := (mem_pull U (Lp.memLp f)).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (mem_pull U (Lp.memLp (f+g))).coeFn_toLp.trans ?_
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    exact ((quasi U).ae_eq_comp (Lp.coeFn_add f g)).trans
      ((mem_pull U (Lp.memLp f)).coeFn_toLp.symm.add
        (mem_pull U (Lp.memLp g)).coeFn_toLp.symm)
  map_smul' c f := by
    apply Lp.ext
    refine (mem_pull U (Lp.memLp (c • f))).coeFn_toLp.trans ?_
    apply EventuallyEq.trans _ (Lp.coeFn_smul c _).symm
    exact ((quasi U).ae_eq_comp (Lp.coeFn_smul c f)).trans
      ((mem_pull U (Lp.memLp f)).coeFn_toLp.symm.const_smul c)

def pull : Scalar q →L[ℂ] Scalar q :=
  (precompose U q).mkContinuous (scale U q).toReal (fun f => by
    change ‖(mem_pull U (Lp.memLp f)).toLp _‖ ≤ _
    rw [Lp.norm_toLp,norm_pull,ENNReal.toReal_mul,Lp.norm_def])

variable {q}

theorem pull_ae (f : Scalar q) :
    ⇑(pull U q f) =ᵐ[volume] (f : X → ℂ) ∘ U :=
  (mem_pull U (Lp.memLp f)).coeFn_toLp

theorem pull_size (f : Scalar q) : ‖pull U q f‖ₑ = scale U q * ‖f‖ₑ := by
  rw [Lp.enorm_def,eLpNorm_congr_ae (pull_ae U f),norm_pull,Lp.enorm_def]

end Curvature.Elliptic.CZ.Frozen
