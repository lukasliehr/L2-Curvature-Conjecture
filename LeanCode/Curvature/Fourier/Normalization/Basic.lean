import Curvature.Angular.Frequency.Dilation
import Curvature.Sobolev.Hs

/-!
# Unitary Fourier normalization with angular frequency

Lemma 63.1 (`st:fm085-1:fourier`). Use the Cartesian dilation on
the actual Borel volume classes with the half-density factor.
Scaling respects all representatives, including vector values.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Fourier.Normalization
open Sobolev (L2Class Domain pairing)
open Angular.Frequency (scale scale_quasi scale_volume)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {r : ℝ} (hr : 0 < r)

omit [InnerProductSpace ℂ E] in
include hr in
theorem scaled_mem {p : ℝ≥0∞} {f : Domain d → E} (hf : MemLp f p) :
    MemLp (f ∘ scale r) p :=
  (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (scale_volume hr)

omit [InnerProductSpace ℂ E] in
include hr in
theorem scaled_size {p : ℝ≥0∞} {f : Domain d → E} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (f ∘ scale r) p volume =
      ENNReal.ofReal (r ^ d) ^ (1 / p).toReal * eLpNorm f p volume := by
  have hm := scale_volume (V := Domain d) hr
  simp only [Domain,finrank_euclideanSpace_fin] at hm
  rw [eLpNorm_comp_measurePreserving (hf.smul_measure _) hm,
    eLpNorm_smul_measure_of_ne_zero (by positivity),smul_eq_mul]

private def pull (u : L2Class d E) : L2Class d E :=
  (scaled_mem hr (Lp.memLp u)).toLp _

omit [InnerProductSpace ℂ E] in
private theorem coe_pull (u : L2Class d E) :
    ⇑(pull hr u) =ᵐ[volume] (u : Domain d → E) ∘ scale r :=
  (scaled_mem hr (Lp.memLp u)).coeFn_toLp

omit [InnerProductSpace ℂ E] in
private theorem pull_mul {s : ℝ} (hs : 0 < s) (h : r * s = 1) (u : L2Class d E) :
    pull hr (pull hs u) = u := by
  refine Lp.ext ((coe_pull hr _).trans (((scale_quasi hr).ae_eq_comp (coe_pull hs u)).trans ?_))
  refine .of_forall fun x => ?_
  simp only [Function.comp_apply,scale,smul_smul,← mul_inv_rev,h,inv_one,one_smul]

private def dilation : L2Class d E ≃ₗ[ℂ] L2Class d E where
  toFun := pull hr
  invFun := pull (inv_pos.mpr hr)
  left_inv := pull_mul (inv_pos.mpr hr) hr (inv_mul_cancel₀ hr.ne')
  right_inv := pull_mul hr (inv_pos.mpr hr) (mul_inv_cancel₀ hr.ne')
  map_add' u v := by
    refine Lp.ext ((coe_pull hr _).trans (((scale_quasi hr).ae_eq_comp
      (Lp.coeFn_add u v)).trans ?_))
    exact ((coe_pull hr u).add (coe_pull hr v)).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' c u := by
    refine Lp.ext ((coe_pull hr _).trans (((scale_quasi hr).ae_eq_comp
      (Lp.coeFn_smul c u)).trans ?_))
    exact ((coe_pull hr u).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

private theorem dilation_norm (u : L2Class d E) :
    ‖dilation hr u‖ = r ^ ((d:ℝ)/2) * ‖u‖ := by
  change ‖pull hr u‖ = _
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (coe_pull hr u),scaled_size hr (Lp.memLp u).1,
    ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]
  norm_num
  ring_nf

private theorem real_map (L : L2Class d E ≃ₗ[ℂ] L2Class d E) (c : ℝ) (x : L2Class d E) :
    L (c • x) = c • L x := L.map_smul_of_tower c x

/-- The transformation taking a Fourier class at frequency η to
the rescaled class at frequency ξ = r η. -/
def unitDilation : L2Class d E ≃ₗᵢ[ℂ] L2Class d E where
  toFun f := (r ^ ((d:ℝ)/2))⁻¹ • dilation hr f
  invFun f := (r ^ ((d:ℝ)/2)) • (dilation hr).symm f
  left_inv f := by
    change (r ^ ((d:ℝ)/2)) • (dilation hr).symm ((r ^ ((d:ℝ)/2))⁻¹ • dilation hr f) = _
    rw [real_map (dilation hr).symm,LinearEquiv.symm_apply_apply,
      smul_inv_smul₀ (by positivity)]
  right_inv f := by
    change (r ^ ((d:ℝ)/2))⁻¹ • dilation hr ((r ^ ((d:ℝ)/2)) • (dilation hr).symm f) = _
    rw [real_map (dilation hr),LinearEquiv.apply_symm_apply,
      inv_smul_smul₀ (by positivity)]
  map_add' f g := by rw [map_add,smul_add]
  map_smul' c f := by rw [map_smul,smul_comm]; rfl
  norm_map' f := by
    change ‖(r ^ ((d:ℝ)/2))⁻¹ • dilation hr f‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by positivity),dilation_norm]
    exact inv_mul_cancel_left₀ (by positivity) _

theorem unitDilation_apply (f : L2Class d E) :
    ⇑(unitDilation hr f) =ᵐ[volume] fun ξ => r ^ (-(d:ℝ)/2) • f (r⁻¹ • ξ) := by
  rw [neg_div,Real.rpow_neg hr.le]
  exact (Lp.coeFn_smul ((r ^ ((d:ℝ)/2))⁻¹) (dilation hr f)).trans
    ((coe_pull hr f).const_smul _)

theorem unitDilation_rep {f : L2Class d E} {g : Domain d → E} (hg : ⇑f =ᵐ[volume] g) :
    ⇑(unitDilation hr f) =ᵐ[volume] fun ξ => r ^ (-(d:ℝ)/2) • g (r⁻¹ • ξ) :=
  (unitDilation_apply hr f).trans (((scale_quasi hr).ae_eq_comp hg).const_smul _)

theorem unitDilation_inverse (f : L2Class d E) :
    (unitDilation hr).symm f = unitDilation (inv_pos.mpr hr) f := by
  change r ^ ((d:ℝ)/2) • (dilation hr).symm f =
    (r⁻¹ ^ ((d:ℝ)/2))⁻¹ • dilation (inv_pos.mpr hr) f
  rw [Real.inv_rpow hr.le,inv_inv]
  rfl

theorem scale_pos : 0 < 2 * π := by positivity

variable [CompleteSpace E]

def frequency : L2Class d E ≃ₗᵢ[ℂ] L2Class d E :=
  (Lp.fourierTransformₗᵢ _ _).trans (unitDilation scale_pos)

theorem frequency_apply (f : L2Class d E) :
    ⇑(frequency f) =ᵐ[volume] fun ξ => (2 * π) ^ (-(d:ℝ)/2) • (𝓕 f) ((2 * π)⁻¹ • ξ) :=
  unitDilation_apply _ (𝓕 f)

theorem frequency_pair (f g : L2Class d E) :
    pairing ℂ (frequency f) (frequency g) = pairing ℂ f g :=
  (frequency (d := d) (E := E)).inner_map_map g f

end Curvature.Fourier.Normalization
