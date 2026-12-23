import Curvature.Aggregation.CapInputs.SpectralCaps
import Curvature.Aggregation.CapOperators
import Curvature.TransportCap.Squares

/-!
# The weighted radial data as classes on a spectral cap

For `st:fd147-3:rays`. For an annular Borel datum `h` with the angular weight `η_ν` each of the four
inputs `h_a = (λ/Λ)^a h` gives, after multiplication by `η_ν`, a class on the spectral cap of the
same centre, frequency and aperture. Its norm is at most `4γ_ν(h)`, since `η_ν ≤ 1` and the
multiplier is at most four on the annulus. The argument does not divide by a mass.
-/

open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Differentiate (unit unit_apply unit_measurable)
open Optical.PhaseSlab (SpectralCap)
open Spectral (angularMul)

/-- A spectral cap and a cap datum of the transport theorem have the same centre, frequency and
aperture. -/
structure SameCap (K : SpectralCap) (D : TransportCap.Datum) : Prop where
  centre : K.ν = D.ν
  frequency : K.Λ = D.Λ
  aperture : K.c = D.c

namespace SameCap

variable {K : SpectralCap} {D : TransportCap.Datum} (h : SameCap K D) {a : ℤ}
include h

theorem cap_eq : K.cap = D.cap := by
  have h₁ : K.δ = D.δ := by
    rw [D.δ_eq,← h.frequency,← h.aperture]
    rfl
  rw [K.cap_eq,h₁,h.centre]
  rfl

/-- The weighted input `η_ν h_a` vanishes off the spectral set of the cap. -/
theorem datum (ha : a ∈ Icc (-2:ℤ) 1) :
    Spectral.Datum K.spectrum (angularMul D.η (D.h a)) where
  borel := (Complex.measurable_ofReal.comp (D.borel_η.comp unit_measurable)).mul (D.h_borel a)
  off ξ hξ := by
    by_cases h₀ : ξ = 0
    · have h₁ : D.h a ξ = 0 := TransportCap.Datum.h_off fun h₂ => by
        have h₃ := TransportCap.Datum.annulus_pos h₂
        rw [h₀,norm_zero] at h₃
        exact lt_irrefl _ h₃
      rw [angularMul,h₁,mul_zero]
    by_cases h₁ : ‖ξ‖ ∈ D.annulus
    · have h₂ : ξ = ‖ξ‖ • (unit ξ : Space) := by
        rw [unit_apply h₀,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h₀),one_smul]
      have h₃ : unit ξ ∉ D.cap := fun h₄ => hξ (by
        rw [h₂]
        refine (K.ray_mem (norm_pos_iff.mpr h₀) (unit ξ)).mpr ⟨?_,h.cap_eq ▸ h₄⟩
        rw [h.frequency]
        exact h₁)
      rw [angularMul,TransportCap.Datum.η_off h₃,Complex.ofReal_zero,zero_mul]
    · rw [angularMul,TransportCap.Datum.h_off h₁,mul_zero]
  square := by
    have h₁ := (CapInputs.spectral_datum D ha).square
    refine h₁.of_le ((Complex.measurable_ofReal.comp (D.borel_η.comp unit_measurable)).mul
      (D.h_borel a)).aestronglyMeasurable (.of_forall fun ξ => ?_)
    rw [angularMul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (D.mem_η _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.mem_η _).2

omit h in
/-- The square norm of `η_ν h_a` is at most `4γ_ν(h)`. -/
theorem weighted_norm (D : TransportCap.Datum) (ha : a ∈ Icc (-2:ℤ) 1) :
    eLpNorm (angularMul D.η (D.h a)) 2 volume ≤ ENNReal.ofReal (4 * D.γ) := by
  have h₁ : eLpNorm (angularMul D.η (D.h a)) 2 volume ^ 2 ≤ ENNReal.ofReal (4 * D.γ) ^ 2 := by
    rw [← ENNReal.ofReal_pow (mul_nonneg zero_le_four D.γ_nonneg),mul_pow,
      ENNReal.ofReal_mul (by norm_num),D.γ_sq,TransportCap.square_norm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    have h₂ := D.mem_η (unit ξ)
    have h₃ : ‖D.h a ξ‖ₑ ≤ ENNReal.ofReal 4 * ‖D.h₀ ξ‖ₑ := by
      rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (TransportCap.Datum.h_le ha ξ)
    have h₄ : ‖((D.η (unit ξ) : ℝ) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (D.η (unit ξ)) := by
      rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg h₂.1,
        ← ENNReal.ofReal_pow h₂.1]
      exact ENNReal.ofReal_le_ofReal (pow_le_of_le_one h₂.1 h₂.2 two_ne_zero)
    rw [angularMul,enorm_mul,mul_pow]
    refine (mul_le_mul' h₄ (pow_le_pow_left' h₃ 2)).trans_eq ?_
    rw [mul_pow,ENNReal.ofReal_pow (by norm_num)]
    ring
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h₁

/-- The weighted input is a class of cap data of norm at most `4γ_ν(h)`. -/
theorem exists_class (ha : a ∈ Icc (-2:ℤ) 1) : ∃ k : K.data,
    K.Represents k (angularMul D.η (D.h a)) ∧ ‖k‖ ≤ 4 * D.γ := by
  obtain ⟨k,hk,hn⟩ := (h.datum ha).cap_class
  refine ⟨k,hk,?_⟩
  have h₁ := hn.trans_le (weighted_norm D ha)
  rw [← ofReal_norm] at h₁
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_four D.γ_nonneg)).mp h₁

end SameCap
end Curvature.Aggregation.PrefixData
