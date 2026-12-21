import Curvature.Sharp.Resolution.Symbols

/-!
# Frequency support, plateau and overlap

Part (a) and (b) of Lemma 23.7. The support inclusions refer to
closed supports, while nonzero values have strict edge bounds.
The low block contains the origin at every enlargement.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable (C : Cutoff) {j N : ℕ} {ξ : X}

private theorem lower_norm (N j : ℕ) (ξ : X) :
    ‖(scale (N+1) / scale j) • ξ‖ = scale (N+1) * ‖ξ‖ / scale j := by
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg (scale_pos _).le (scale_pos _).le),div_mul_eq_mul_div]

private theorem upper_norm (N j : ℕ) (ξ : X) :
    ‖(scale N * scale j)⁻¹ • ξ‖ = ‖ξ‖ / (scale N * scale j) := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos (scale_pos _) (scale_pos _)).le),
    div_eq_inv_mul]

private theorem norm_order (N j : ℕ) (ξ : X) :
    ‖(scale N * scale j)⁻¹ • ξ‖ ≤ ‖(scale (N+1) / scale j) • ξ‖ := by
  rw [upper_norm,lower_norm,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_self (norm_nonneg ξ) (one_le_scale N)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_scale _))) (scale_pos j).le

theorem wide_range (N j : ℕ) (ξ : X) : wide C N j ξ ∈ Icc (0:ℝ) 1 := by
  unfold wide
  split_ifs
  · rw [sub_zero]
    exact cutoff_range C _
  · exact ⟨sub_nonneg.mpr (C.radial _ _ (norm_order N j ξ)),
      (sub_le_self _ (cutoff_range C _).1).trans (cutoff_range C _).2⟩

theorem wide_one (h : ξ ∈ band N j) : wide C N j ξ = 1 := by
  have ha := mul_pos (scale_pos N) (scale_pos j)
  have he : ‖(scale N * scale j)⁻¹ • ξ‖ ≤ 1 := by
    rw [upper_norm,div_le_one ha]
    exact h.1
  rw [wide,C.one _ he]
  split_ifs with hj
  · rw [sub_zero]
  · have hh := h.2.resolve_left hj
    have hu : 2 ≤ ‖(scale (N+1) / scale j) • ξ‖ := by
      rw [lower_norm,le_div_iff₀ (scale_pos j),scale_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh zero_le_two
    rw [C.zero _ hu,sub_zero]

theorem wide_upper (h : wide C N j ξ ≠ 0) : ‖ξ‖ < scale (N+1) * scale j := by
  by_contra! hh
  have he : 2 ≤ ‖(scale N * scale j)⁻¹ • ξ‖ := by
    rw [upper_norm,le_div_iff₀ (mul_pos (scale_pos N) (scale_pos j))]
    rwa [scale_succ,mul_assoc] at hh
  apply h
  rw [wide,C.zero _ he,C.zero _ (he.trans (norm_order N j ξ)),ite_self,sub_self]

theorem wide_lower (hj : 0 < j) (h : wide C N j ξ ≠ 0) : scale j < scale (N+1) * ‖ξ‖ := by
  by_contra! hh
  have he : ‖(scale (N+1) / scale j) • ξ‖ ≤ 1 := by
    rw [lower_norm,div_le_one (scale_pos j)]
    exact hh
  exact h (by rw [wide,if_neg hj.ne',C.one _ he,C.one _ ((norm_order N j ξ).trans he),sub_self])

theorem wide_mem (h : wide C N j ξ ≠ 0) : ξ ∈ band (N+1) j :=
  ⟨(wide_upper C h).le,(Nat.eq_zero_or_pos j).imp_right fun hj => (wide_lower C hj h).le⟩

theorem wide_support (N j : ℕ) : tsupport (wide C N j) ⊆ band (N+1) j :=
  closure_minimal (fun _ hx => wide_mem C hx) (band_closed _ _)

theorem wide_compact (N j : ℕ) : HasCompactSupport (wide C N j) :=
  (band_compact (N+1) j).of_isClosed_subset (isClosed_tsupport _) (wide_support C N j)

theorem p_range (j : ℕ) (ξ : X) : p C j ξ ∈ Icc (0:ℝ) 1 := wide_range C 0 j ξ

theorem p_upper (h : p C j ξ ≠ 0) : ‖ξ‖ < 2 * scale j := by
  simpa only [zero_add,scale_one] using wide_upper C (N := 0) h

theorem p_lower (hj : 0 < j) (h : p C j ξ ≠ 0) : scale j < 2 * ‖ξ‖ := by
  simpa only [zero_add,scale_one] using wide_lower C (N := 0) hj h

theorem p_mem (h : p C j ξ ≠ 0) : ξ ∈ band 1 j := wide_mem C (N := 0) h

theorem p_support (j : ℕ) : tsupport (p C j) ⊆ band 1 j := wide_support C 0 j

theorem p_compact (j : ℕ) : HasCompactSupport (p C j) := wide_compact C 0 j

theorem p_weight (h : p C j ξ ≠ 0) : scale j ≤ weight ξ ∧ weight ξ ≤ 14 * scale j :=
  weight_core (p_mem C h)

theorem p_adjacent {k : ℕ} (hj : p C j ξ ≠ 0) (hk : p C k ξ ≠ 0) (hjk : j < k) :
    k = j+1 := by
  rw [p_eq] at hj hk
  exact C.adjacent hjk hj hk

theorem p_overlap (ξ : X) : {j | p C j ξ ≠ 0}.encard ≤ 2 := by
  simp only [p_eq]
  exact C.overlap _

theorem wide_mul_p (hN : 1 ≤ N) (j : ℕ) (ξ : X) : wide C N j ξ * p C j ξ = p C j ξ := by
  by_cases hh : p C j ξ = 0
  · rw [hh,mul_zero]
  rw [wide_one C (band_mono hN j (p_mem C hh)),one_mul]

end Curvature.Sharp
