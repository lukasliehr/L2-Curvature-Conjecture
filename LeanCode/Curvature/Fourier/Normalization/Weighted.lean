import Curvature.Fourier.Normalization.Basic
import Curvature.Sobolev.Inclusion

/-!
# Weighted angular-frequency integrals

For Lemma 63.1 (`st:fm085-1:fourier`), carry out the substitution
before assuming finiteness. The Jacobian cancels the square of the
normalizing factor even for an infinite integral.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Fourier.Normalization
open Sobolev (L2Class Domain pairing kernel weight Hs weight_pos)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {s r : ℝ}

private theorem cancellation (hr : 0 < r) (d : ℕ) :
    ‖r ^ (-(d:ℝ)/2)‖ₑ ^ 2 * ENNReal.ofReal (r ^ d) = 1 := by
  have hc := (Real.rpow_pos_of_pos hr (-(d:ℝ)/2)).le
  rw [← ofReal_norm,Real.norm_of_nonneg hc,← ENNReal.ofReal_pow hc,
    ← ENNReal.ofReal_mul (sq_nonneg _),← Real.rpow_mul_natCast hr.le,← Real.rpow_natCast,
    ← Real.rpow_add hr,show -(d:ℝ)/2 * ((2:ℕ):ℝ) + d = 0 by push_cast; ring,
    Real.rpow_zero,ENNReal.ofReal_one]

private theorem substitute (hr : 0 < r) (F : Domain d → ℝ≥0∞) :
    (∫⁻ x, F (r⁻¹ • x)) = ENNReal.ofReal (r ^ d) * ∫⁻ y, F y := by
  have hs : Function.Surjective (fun y : Domain d => (0 : Domain d) + r⁻¹ • y) :=
    fun x => ⟨r • x,by simp only [zero_add,inv_smul_smul₀ hr.ne']⟩
  have h := dilation_lintegral volume 0 (inv_pos.mpr hr) univ F
  rw [image_univ,hs.range_eq,Measure.restrict_univ] at h
  simpa only [zero_add,Domain,finrank_euclideanSpace_fin,inv_pow,inv_inv] using h

theorem weighted_dilation (hr : 0 < r) (W : Domain d → ℝ≥0∞) (v : L2Class d E) :
    (∫⁻ ξ, W ξ * ‖unitDilation hr v ξ‖ₑ ^ 2) =
      ∫⁻ η, W (r • η) * ‖v η‖ₑ ^ 2 := by
  let c := r ^ (-(d:ℝ)/2)
  let F (η : Domain d) := W (r • η) * ‖v η‖ₑ ^ 2
  calc
    _ = ∫⁻ ξ, ‖c‖ₑ ^ 2 * F (r⁻¹ • ξ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [unitDilation_apply hr v] with ξ hξ
      simp only [F,c,hξ,enorm_smul,mul_pow,smul_inv_smul₀ hr.ne']
      exact mul_left_comm ..
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top),substitute hr F,
        ← mul_assoc,cancellation hr,one_mul]

variable [CompleteSpace E]

theorem weighted (s : ℝ) (v : L2Class d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^s) * ‖frequency v ξ‖ₑ^2) =
      ∫⁻ η, ENNReal.ofReal ((1+4*π^2*‖η‖^2)^s) * ‖(𝓕 v : L2Class d E) η‖ₑ^2 := by
  refine (weighted_dilation scale_pos (fun ξ => ENNReal.ofReal ((1+‖ξ‖^2)^s))
    (𝓕 v : L2Class d E)).trans ?_
  refine lintegral_congr fun η => ?_
  rw [norm_smul,Real.norm_of_nonneg scale_pos.le,mul_pow,mul_pow]
  norm_num

def standard (s : ℝ) (v : L2Class d E) (ξ : Domain d) :=
  weight ξ ^ s • (𝓕 v : L2Class d E) ξ

theorem standard_measurable (s : ℝ) (v : L2Class d E) :
    AEStronglyMeasurable (standard s v) volume :=
  (Sobolev.continuous_weight.measurable.pow_const s).aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable (𝓕 v : L2Class d E))

theorem weighted_class (s : ℝ) (v : L2Class d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^s) * ‖frequency v ξ‖ₑ^2) =
      eLpNorm (standard s v) 2 volume ^ 2 := by
  have he : eLpNorm (standard s v) 2 volume ^ 2 = ∫⁻ ξ, ‖standard s v ξ‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := standard s v) (μ := volume)
      (p := 2) two_ne_zero
  rw [weighted,he]
  refine lintegral_congr fun ξ => ?_
  have hp := (Real.rpow_pos_of_pos (weight_pos ξ) s).le
  rw [standard,enorm_smul,mul_pow]
  congr 1
  rw [← ofReal_norm,Real.norm_of_nonneg hp,← ENNReal.ofReal_pow hp,
    ← Sobolev.weight_sq,← Real.rpow_natCast_mul (weight_pos ξ).le,
    ← Real.rpow_mul_natCast (weight_pos ξ).le,mul_comm _ s]

theorem weighted_finite (hs : 0 ≤ s) (v : L2Class d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^s) * ‖frequency v ξ‖ₑ^2) < ⊤ ↔
      v ∈ Set.range (Hs.physical hs) := by
  rw [weighted_class,Hs.mem_range_physical_iff]
  change eLpNorm (standard s v) 2 volume ^ 2 < ⊤ ↔ MemLp (standard s v) 2
  constructor
  · intro hn
    refine ⟨standard_measurable _ _,lt_top_iff_ne_top.mpr fun h => ?_⟩
    rw [h] at hn
    simp at hn
  · exact fun h => (ENNReal.pow_ne_top h.2.ne).lt_top

theorem weighted_norm (hs : 0 ≤ s) (u : Hs s d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^s) * ‖frequency (Hs.physical hs u) ξ‖ₑ^2) = ‖u‖ₑ ^ 2 := by
  have h : standard s (Hs.physical hs u) =ᵐ[volume] u.stored := by
    filter_upwards [Hs.fourier_physical hs u] with ξ hξ
    rw [standard,hξ,u.recover]
  rw [weighted_class,eLpNorm_congr_ae h,← Lp.enorm_def]
  rfl

end Curvature.Fourier.Normalization
