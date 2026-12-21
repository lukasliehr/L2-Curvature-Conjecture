import Curvature.Sharp.Sobolev.Radial

/-!
# Low-frequency cutoff

On the disk apply Cauchy–Schwarz with the inverse power of the
frequency radius. Integral Plancherel bounds the inverse transform
by the same constant almost everywhere in the physical plane.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


theorem radius_ae : ∀ᵐ ξ : X, 0 < radius ξ := by
  have hh : ∀ᵐ ξ : X, ξ ∉ ({0} : Set X) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0:X))
  exact hh.mono fun _ h => radius_pos h

variable {R : ℝ} [InnerProductSpace ℂ E]

theorem low_bound (hs : s ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (u : X → E)
    (hu : AEStronglyMeasurable (homogeneousWeight s u) volume) :
    eLpNorm ((low R).indicator u) 1 volume ≤
      ENNReal.ofReal (D s * R ^ (1-s)) * eLpNorm (homogeneousWeight s u) 2 volume := by
  have he : (low R).indicator u =ᵐ[volume] reciprocal s R • homogeneousWeight s u := by
    filter_upwards [radius_ae] with ξ hξ
    by_cases h : ξ ∈ low R
    · rw [Pi.smul_apply',reciprocal,indicator_of_mem h,indicator_of_mem h,
        homogeneousWeight,smul_smul,← Real.rpow_add hξ,neg_add_cancel,Real.rpow_zero,one_smul]
    · rw [Pi.smul_apply',reciprocal,indicator_of_notMem h,indicator_of_notMem h,zero_smul]
  rw [eLpNorm_congr_ae he,← reciprocal_norm hs hR]
  exact eLpNorm_smul_le_mul_eLpNorm hu (reciprocal_measurable _ _).aestronglyMeasurable

variable [CompleteSpace E]

theorem low_inverse (hs : s ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (u : L2Class 2 E)
    (hu : MemLp (homogeneousWeight s u) 2) {B : ℝ}
    (hb : eLpNorm (homogeneousWeight s u) 2 volume ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    let m := (Lp.memLp u).indicator (measurable_low R)
    ∀ᵐ x, ‖(𝓕⁻ (m.toLp _) : L2Class 2 E) x‖ ≤ D s * R ^ (1-s) * B := by
  intro m
  have hD := D_pos hs
  have hn := low_bound hs hR u hu.1
  have hi : Integrable ((low R).indicator u) :=
    memLp_one_iff_integrable.mp ⟨m.1,hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩
  have hl := memLp_one_iff_integrable.mpr hi
  have h₀ : ‖hl.toLp _‖ ≤ D s * R ^ (1-s) * B := by
    rw [Lp.norm_toLp]
    have h : eLpNorm ((low R).indicator u) 1 volume ≤ ENNReal.ofReal (D s * R ^ (1-s) * B) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact hn.trans (mul_le_mul_right hb _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))
  filter_upwards [(Sobolev.integral_plancherel hi m).2] with x hx
  rw [hx,← Sobolev.kernel_integral_congr hl.coeFn_toLp (2*π) x]
  exact (Sobolev.norm_kernel_integral_le (hl.toLp _) _ x).trans h₀

theorem tail_norm (u : L2Class 2 E) (R : ℝ) :
    let m := (Lp.memLp u).indicator (measurable_low R)
    eLpNorm (⇑((𝓕⁻ u : L2Class 2 E) - (𝓕⁻ (m.toLp _) : L2Class 2 E))) 2 volume =
      eLpNorm ((low R)ᶜ.indicator u) 2 volume := by
  intro m
  have he : (⇑(u - m.toLp _)) =ᵐ[volume] (low R)ᶜ.indicator u := by
    filter_upwards [Lp.coeFn_sub u (m.toLp _),m.coeFn_toLp] with ξ hξ he
    rw [hξ,Pi.sub_apply,he]
    by_cases h : ξ ∈ low R <;> simp [h]
  have hh (f g : L2Class 2 E) : 𝓕 (f-g) = 𝓕 f - 𝓕 g :=
    map_sub (fourierCLM ℂ (L2Class 2 E)) f g
  rw [← Lp.enorm_def,← ofReal_norm,← Lp.norm_fourier_eq,
    hh, fourier_fourierInv_eq,fourier_fourierInv_eq,ofReal_norm,Lp.enorm_def,
    eLpNorm_congr_ae he]

end Curvature.Sharp.PlaneSobolev
