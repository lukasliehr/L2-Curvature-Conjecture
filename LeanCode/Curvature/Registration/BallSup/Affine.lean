import Curvature.Registration.BallSup.Basic
import Curvature.Measure.Dilation
import Curvature.Analysis.FiniteHolder

/-!
# Contracting a ball toward one of its points

Lemma 32.16 (`st:fm034-2:ball-sup`). The dimension-three scaling
of the L⁴ norm contributes exactly the power −3/4 of time.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Registration.BallSup
open Harmonic (X)

abbrev μ (r : ℝ) : Measure X := volume.restrict (ball 0 r)

def segment (x : X) (t : ℝ) (y : X) := (1-t) • x + t • y

variable {x : X} {r t : ℝ}

theorem mem_segment (hx : x ∈ ball 0 r) (ht : t ∈ Icc (0:ℝ) 1) :
    MapsTo (segment x t) (ball 0 r) (ball 0 r) :=
  fun _ hy => convex_ball _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem contract {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : MemLp f 4 (μ r)) (hx : x ∈ ball 0 r) (ht : t ∈ Ioo (0:ℝ) 1) :
    MemLp (f ∘ segment x t) 4 (μ r) ∧
    lpNorm (f ∘ segment x t) 4 (μ r) ≤ t ^ (-(3:ℝ)/4) * lpNorm f 4 (μ r) := by
  let a := ENNReal.ofReal ((t ^ 3)⁻¹)
  have he : (μ r).map (segment x t) =
      a • volume.restrict (segment x t '' ball (0:X) r) := by
    simpa only [X,finrank_euclideanSpace_fin] using!
      dilation_map_restrict volume ((1-t) • x) ht.1 (ball 0 r)
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hh : MemLp f 4 ((μ r).map (segment x t)) := by
    rw [he]
    exact (hf.mono_measure (Measure.restrict_mono_set _
      (mem_segment hx (Ioo_subset_Icc_self ht)).image_subset)).smul_measure ha
  have hm : AEMeasurable (segment x t) (μ r) :=
    (show Continuous (segment x t) by unfold segment; fun_prop).measurable.aemeasurable
  have hk := hh.comp_of_map hm
  refine ⟨hk,?_⟩
  rw [← toReal_eLpNorm hk.1,← toReal_eLpNorm hf.1,← eLpNorm_map_measure hh.1 hm,he,
    eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul,ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow]
  have h₀ := ht.1
  have hpow : a.toReal ^ (1 / (4:ℝ≥0∞)).toReal = t ^ (-(3:ℝ)/4) := by
    simp only [a,ENNReal.toReal_ofReal (by positivity : 0 ≤ (t ^ 3)⁻¹),ENNReal.toReal_div,
      ENNReal.toReal_one,ENNReal.toReal_ofNat]
    rw [← Real.rpow_neg_one,← Real.rpow_natCast,← Real.rpow_mul h₀.le,
      ← Real.rpow_mul h₀.le]
    norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure _
    (Measure.restrict_mono_set _ (mem_segment hx (Ioo_subset_Icc_self ht)).image_subset)))
    (by positivity)

theorem mean {E : Type*} [NormedAddCommGroup E] {f : X → E} (hr : 0 < r)
    (hf : MemLp f 4 (μ r)) :
    Integrable f (μ r) ∧ (∫ y, ‖f y‖ ∂μ r) ≤
      (volume (ball (0:X) r)).toReal ^ ((3:ℝ)/4) * lpNorm f 4 (μ r) := by
  obtain ⟨hm,h⟩ := lpNorm_restrict_le_of_le (by norm_num : (1:ℝ≥0∞) ≤ 4)
    (measure_ball_pos _ _ hr) measure_ball_lt_top hf
  rw [lpNorm_one_eq_integral_norm hm.1,
    show 1 / (1:ℝ≥0∞).toReal - 1 / (4:ℝ≥0∞).toReal = (3:ℝ)/4 by norm_num] at h
  exact ⟨memLp_one_iff_integrable.mp hm,h⟩

end Curvature.Registration.BallSup
