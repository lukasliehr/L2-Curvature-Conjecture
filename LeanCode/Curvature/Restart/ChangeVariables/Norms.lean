import Curvature.Restart.ChangeVariables.Determinant

/-!
# Pullback of arrays in the extended norms

In `st:fm198-1:change-variables` both sides use volume restricted
to the respective open sets. Pullback preserves exceptional sets in
both directions. The supremum statement allows infinite values.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Restart.ChangeVariables
variable {F : OpenPartialHomeomorph X X} {L : ℝ}
    (hF : ContDiffOn ℝ ∞ F F.source) (hG : ContDiffOn ℝ ∞ F.symm F.target)

variable {V : Type*} [NormedAddCommGroup V] {f : X → V}

theorem measurable [SecondCountableTopology V] (hG : ContDiffOn ℝ ∞ F.symm F.target)
    (hf : AEStronglyMeasurable f (volume.restrict F.target)) :
    AEStronglyMeasurable (f ∘ F) (volume.restrict F.source) := by
  borelize V
  exact (chart_pullback_measurable (Φ := F) (hG.of_le (by simp))
    hf.aemeasurable.nullMeasurable).aestronglyMeasurable

private theorem top_le (hG : ContDiffOn ℝ ∞ F.symm F.target) (f : X → V) :
    eLpNorm (f ∘ F) ⊤ (volume.restrict F.source) ≤ eLpNorm f ⊤ (volume.restrict F.target) := by
  rw [eLpNorm_exponent_top,eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ (ae_iff.mpr ?_)
  exact chart_preimage_null (Φ := F) (hG.of_le (by simp))
    (ae_iff.mp (ENNReal.ae_le_essSup (μ := volume.restrict F.target) fun y => ‖f y‖ₑ))

theorem cancel (F : OpenPartialHomeomorph X X) (f : X → V) (q : ℝ≥0∞) :
    eLpNorm ((f ∘ F) ∘ F.symm) q (volume.restrict F.target) =
      eLpNorm f q (volume.restrict F.target) := by
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem F.open_target.measurableSet] with y hy
  simp only [Function.comp_apply,F.right_inv hy]

private theorem two_sq (f : X → V) (U : Set X) :
    eLpNorm f 2 (volume.restrict U) ^ 2 = ∫⁻ x in U, ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume.restrict U)
    (p := 2) two_ne_zero

private theorem factor (hL : 0 < L) :
    (ENNReal.ofReal (L ^ (3/2:ℝ))) ^ 2 = ENNReal.ofReal (L^3) := by
  rw [← ENNReal.ofReal_pow (by positivity),← Real.rpow_mul_natCast hL.le]
  norm_num

include hF hG

omit [NormedAddCommGroup V] in
theorem ae_iff_comp {g : X → V} :
    (f ∘ F =ᵐ[volume.restrict F.source] g ∘ F) ↔ f =ᵐ[volume.restrict F.target] g := by
  refine ⟨fun h => ?_,chart_pullback_ae (Φ := F) (hG.of_le (by simp))⟩
  have he := chart_pullback_ae (Φ := F.symm) (hF.of_le (by simp)) h
  filter_upwards [he,ae_restrict_mem F.open_target.measurableSet] with y hy hm
  simpa only [Function.comp_apply,F.right_inv hm] using hy

theorem pullback_top (f : X → V) :
    eLpNorm (f ∘ F) ⊤ (volume.restrict F.source) = eLpNorm f ⊤ (volume.restrict F.target) :=
  le_antisymm (top_le (F := F) hG f) ((cancel F f ⊤).symm.trans_le
    (top_le (F := F.symm) hF (f ∘ F)))

theorem reverse_two (hL : 0 < L)
    (hb : eLpNorm (fderiv ℝ F) ⊤ (volume.restrict F.source) ≤ ENNReal.ofReal L) (f : X → V) :
    eLpNorm f 2 (volume.restrict F.target) ≤
      ENNReal.ofReal (L ^ (3/2:ℝ)) * eLpNorm (f ∘ F) 2 (volume.restrict F.source) := by
  have hd (x) (hx : x ∈ F.source) : HasFDerivWithinAt F (fderiv ℝ F x) F.source x :=
    ((hF.contDiffAt (F.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hj := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    F.open_source.measurableSet hd F.injOn (fun y => ‖f y‖ₑ ^ 2)
  rw [F.image_source_eq_target] at hj
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow,two_sq,two_sq,factor hL,hj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' F.open_source.measurableSet fun x hx =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (jacobian hF hG hL hb x hx)) _

theorem pullback_two (hL : 0 < L)
    (hb : eLpNorm (fderiv ℝ F.symm) ⊤ (volume.restrict F.target) ≤ ENNReal.ofReal L)
    (f : X → V) :
    eLpNorm (f ∘ F) 2 (volume.restrict F.source) ≤
      ENNReal.ofReal (L ^ (3/2:ℝ)) * eLpNorm f 2 (volume.restrict F.target) := by
  have h := reverse_two (F := F.symm) hG hF hL hb (f ∘ F)
  rw [F.symm_source,cancel] at h
  exact h

theorem mem_two [SecondCountableTopology V] (hL : 0 < L)
    (hb : eLpNorm (fderiv ℝ F.symm) ⊤ (volume.restrict F.target) ≤ ENNReal.ofReal L)
    (hf : MemLp f 2 (volume.restrict F.target)) :
    MemLp (f ∘ F) 2 (volume.restrict F.source) :=
  ⟨measurable (F := F) hG hf.1,(pullback_two hF hG hL hb f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

end Curvature.Restart.ChangeVariables
