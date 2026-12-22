import Curvature.Measure.Dilation
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Dilation of restricted Lᵖ classes

Lemma `st:xb-038:dilation-norm`. Restrict volume before taking the
pushforward. The identity for extended norms also covers p = ∞ with
the convention that the inverse real exponent is zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.DilationNorm

local notation "X" => EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] {A : Set X} {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞}

theorem measurable (hA : MeasurableSet A) : MeasurableSet ((fun y => R • y) ⁻¹' A) :=
  hA.preimage (by fun_prop)

include hR

theorem preserving (A : Set X) :
    MeasurePreserving (fun y => R • y) (volume.restrict ((fun y => R • y) ⁻¹' A))
      (ENNReal.ofReal ((R^3)⁻¹) • volume.restrict A) := by
  have hs : Function.Surjective (fun y : X => R • y) :=
    fun x => ⟨R⁻¹ • x,smul_inv_smul₀ hR.ne' x⟩
  refine ⟨(by fun_prop),?_⟩
  simpa only [zero_add,finrank_euclideanSpace_fin,image_preimage_eq A hs] using
    dilation_map_restrict volume (0 : X) hR ((fun y => R • y) ⁻¹' A)

omit [NormedAddCommGroup E] in
theorem congr {f g : X → E} (he : f =ᵐ[volume.restrict A] g) :
    (fun y => f (R • y)) =ᵐ[volume.restrict ((fun y => R • y) ⁻¹' A)] fun y => g (R • y) :=
  (preserving hR A).quasiMeasurePreserving.ae_eq_comp (Measure.smul_absolutelyContinuous.ae_le he)

theorem mem {f : X → E} (hf : MemLp f p (volume.restrict A)) :
    MemLp (fun y => f (R • y)) p (volume.restrict ((fun y => R • y) ⁻¹' A)) :=
  (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (preserving hR A)

theorem extended (A : Set X) (p : ℝ≥0∞) (f : X → E) :
    eLpNorm (fun y => f (R • y)) p (volume.restrict ((fun y => R • y) ⁻¹' A)) =
      ENNReal.ofReal (R ^ (-3 / p.toReal)) * eLpNorm f p (volume.restrict A) := by
  have hm : MeasurableEmbedding (fun y : X => R • y) := by
    simpa only [dilationEquiv,zero_add] using! (dilationEquiv (0 : X) hR).measurableEmbedding
  change eLpNorm (f ∘ fun y => R • y) p _ = _
  rw [← hm.eLpNorm_map_measure,(preserving hR A).map_eq,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne',smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (R^3)⁻¹ by positivity) ENNReal.toReal_nonneg]
  have he : (R^3)⁻¹ = R ^ (-(3:ℝ)) := by rw [Real.rpow_neg hR.le]; norm_num
  rw [he,← Real.rpow_mul hR.le,ENNReal.toReal_div,ENNReal.toReal_one,← mul_div_assoc,mul_one]

def pull (F : Lp E p (volume.restrict A)) :
    Lp E p (volume.restrict ((fun y => R • y) ⁻¹' A)) :=
  (mem hR (Lp.memLp F)).toLp _

theorem pull_ae (F : Lp E p (volume.restrict A)) :
    ⇑(pull hR F) =ᵐ[volume.restrict ((fun y => R • y) ⁻¹' A)] fun y => F (R • y) :=
  (mem hR (Lp.memLp F)).coeFn_toLp

theorem norm_pull [Fact (1 ≤ p)] (F : Lp E p (volume.restrict A)) :
    ‖pull hR F‖ = R ^ (-3 / p.toReal) * ‖F‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (pull_ae hR F),extended hR,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),Lp.norm_def]

end Curvature.DilationNorm
