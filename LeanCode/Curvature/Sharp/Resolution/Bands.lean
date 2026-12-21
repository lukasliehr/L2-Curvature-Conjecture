import Curvature.Sharp.Setting.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dyadic scales and closed planar frequency bands

Definitions 23.6(1),(3) and Lemma 23.7(b). The lower edge is
written multiplicatively so it also covers frequencies below
one, where subtracting natural exponents would lose information.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

def scale (j : ℕ) : ℝ := 2 ^ j

variable {N M j k : ℕ} {ξ : X}

@[simp] theorem scale_zero : scale 0 = 1 := pow_zero _
@[simp] theorem scale_one : scale 1 = 2 := pow_one _

theorem scale_add (j k : ℕ) : scale (j+k) = scale j * scale k := pow_add _ _ _

theorem scale_succ (j : ℕ) : scale (j+1) = 2 * scale j := pow_succ' _ _

theorem one_le_scale (j : ℕ) : 1 ≤ scale j := one_le_pow₀ (by norm_num)

theorem scale_pos (j : ℕ) : 0 < scale j := zero_lt_one.trans_le (one_le_scale j)

theorem scale_mono : Monotone scale := fun _ _ h => pow_le_pow_right₀ (by norm_num) h

theorem scale_atTop : Tendsto scale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)

def band (N j : ℕ) : Set X :=
  {ξ | ‖ξ‖ ≤ scale N * scale j ∧ (j = 0 ∨ scale j ≤ scale N * ‖ξ‖)}

theorem band_zero (N : ℕ) : band N 0 = closedBall 0 (scale N) := by
  ext ξ
  simp [band]

theorem band_pos (hj : 0 < j) : ξ ∈ band N j ↔
    ‖ξ‖ ∈ Icc ((scale N)⁻¹ * scale j) (scale N * scale j) := by
  simp only [band,mem_setOf_eq,hj.ne',false_or,mem_Icc,inv_mul_le_iff₀ (scale_pos N),and_comm]

theorem band_closed (N j : ℕ) : IsClosed (band N j) := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · rw [band_zero]
    exact isClosed_closedBall
  · rw [show band N j = norm ⁻¹' Icc ((scale N)⁻¹ * scale j) (scale N * scale j)
      from Set.ext fun _ => band_pos hj]
    exact isClosed_Icc.preimage continuous_norm

theorem band_compact (N j : ℕ) : IsCompact (band N j) :=
  (isCompact_closedBall (0:X) (scale N * scale j)).of_isClosed_subset (band_closed N j)
    fun _ h => mem_closedBall_zero_iff.mpr h.1

theorem band_mono (h : N ≤ M) (j : ℕ) : band N j ⊆ band M j := by
  rintro ξ ⟨hu,hl⟩
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right (scale_mono h) (scale_pos j).le),
    hl.imp_right fun h' => h'.trans (mul_le_mul_of_nonneg_right (scale_mono h) (norm_nonneg _))⟩

@[simp] theorem neg_mem_band : -ξ ∈ band N j ↔ ξ ∈ band N j := by simp [band]

theorem weight_lower (ξ : X) : 2 * ‖ξ‖ ≤ weight ξ := by
  apply le_of_sq_le_sq _ (weight_pos ξ).le
  rw [Sobolev.weight_sq,mul_pow]
  have h : (2:ℝ)^2 ≤ 4 * π^2 := by nlinarith [Real.pi_gt_three]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

theorem weight_upper (ξ : X) : weight ξ ≤ 1 + 2 * π * ‖ξ‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.weight_sq]
  nlinarith [mul_nonneg Real.pi_pos.le (norm_nonneg ξ)]

theorem weight_scale (h : ξ ∈ band (N+1) j) :
    scale j ≤ scale N * weight ξ ∧ weight ξ ≤ 14 * (scale N * scale j) := by
  obtain ⟨hu,hl⟩ := h
  rw [scale_succ] at hu hl
  have hp := one_le_scale N
  have hq := one_le_scale j
  constructor
  · rcases hl with rfl|hl
    · rw [scale_zero]
      exact one_le_mul_of_one_le_of_one_le hp (Sobolev.one_le_weight ξ)
    · rw [mul_comm 2, mul_assoc] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left (weight_lower ξ) (scale_pos N).le)
  · have hh := one_le_mul_of_one_le_of_one_le hp hq
    refine (weight_upper ξ).trans ?_
    have he := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * π)
    have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (zero_le_one.trans hh)
    linarith

theorem weight_band (h : ξ ∈ band (N+1) j) :
    (scale N)⁻¹ * scale j ≤ weight ξ ∧ weight ξ ≤ scale (N+4) * scale j := by
  rw [inv_mul_le_iff₀ (scale_pos N)]
  refine ⟨(weight_scale h).1,(weight_scale h).2.trans ?_⟩
  rw [scale_add,mul_assoc]
  have h₁ := scale_pos N
  have h₂ := scale_pos j
  rw [show scale 4 = 16 by norm_num [scale]]
  linarith [mul_pos h₁ h₂]

theorem weight_core (h : ξ ∈ band 1 j) : scale j ≤ weight ξ ∧ weight ξ ≤ 14 * scale j := by
  simpa only [scale_zero,one_mul] using weight_scale (N := 0) h

/-- Membership of the Fourier class in the prescribed closed band. -/
def Localized {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N j : ℕ) (f : L2Class 2 E) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ band N j → (𝓕 f : L2Class 2 E) ξ = 0

theorem Localized.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {f : L2Class 2 E} (h : Localized N j f) (hn : N ≤ M) : Localized M j f :=
  Filter.Eventually.mono h fun _ hx ho => hx (fun hu => ho (band_mono hn j hu))

end Curvature.Sharp
