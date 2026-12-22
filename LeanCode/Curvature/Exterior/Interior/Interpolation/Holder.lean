import Curvature.Sequence.Holder

/-!
# Hölder estimate and power cancellation

For `st:fd094-1:schauder-step` the third factor in the integral is
the (p-2)-power of the weighted gradient. Use the same estimate
on any restricted measure and treat zero gradient separately.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Exterior.Interior.Interpolation

variable {α V : Type} [MeasurableSpace α] [NormedAddCommGroup V] {ν : Measure α}
    {p : ℝ} {u b g : α → ℝ} {v : α → V}

theorem powers (hp : 2 < p) :
    (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal p)⁻¹ +
      (ENNReal.ofReal p / ENNReal.ofReal (p-2))⁻¹ = (1:ℝ≥0∞)⁻¹ := by
  have hp' : 0 < p := by linarith
  rw [ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inr (ENNReal.ofReal_pos.mpr hp').ne'),
    ← ENNReal.ofReal_div_of_pos hp',← ENNReal.ofReal_inv_of_pos hp',
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) hp'.le),inv_one,
    ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring

theorem integral_estimate (hp : 2 < p)
    (hu : MemLp u (ENNReal.ofReal p) ν) (hb : MemLp b (ENNReal.ofReal p) ν)
    (hv : MemLp v (ENNReal.ofReal p) ν)
    (he : ∀ᵐ x ∂ν, ‖g x‖ ≤ p * (‖u x‖ * b x * ‖v x‖ ^ (p-2))) :
    ‖∫ x, g x ∂ν‖ ≤ p * (lpNorm u (ENNReal.ofReal p) ν *
      lpNorm b (ENNReal.ofReal p) ν * lpNorm v (ENNReal.ofReal p) ν ^ (p-2)) := by
  have hq := sub_pos.mpr hp
  have hw := hv.norm_rpow_div (ENNReal.ofReal (p-2))
  rw [ENNReal.toReal_ofReal hq.le] at hw
  have hw' : lpNorm (fun x => ‖v x‖ ^ (p-2)) (ENNReal.ofReal p / ENNReal.ofReal (p-2)) ν =
      lpNorm v (ENNReal.ofReal p) ν ^ (p-2) := by
    rw [← toReal_eLpNorm hw.1,← toReal_eLpNorm hv.1,Sequence.power_norm _ hq,
      ENNReal.toReal_rpow]
  let f : Fin 3 → α → ℝ := ![fun x => ‖u x‖,b,fun x => ‖v x‖ ^ (p-2)]
  let q : Fin 3 → ℝ≥0∞ :=
    ![ENNReal.ofReal p,ENNReal.ofReal p,ENNReal.ofReal p / ENNReal.ofReal (p-2)]
  have hs : ∑ i, (q i)⁻¹ = (1:ℝ≥0∞)⁻¹ := by simpa [q,Fin.sum_univ_three] using powers hp
  have hf (i : Fin 3) (_ : i ∈ Finset.univ) : MemLp (f i) (q i) ν := by
    fin_cases i
    · exact hu.norm
    · exact hb
    · exact hw
  obtain ⟨h,h'⟩ := holder_finset_prod Finset.univ_nonempty hs hf
  have hbound : ∀ᵐ x ∂ν, ‖g x‖ ≤ p * ∏ i, f i x := by
    simpa [Fin.prod_univ_three,f] using he
  refine (norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp h).const_mul p)
    hbound).trans ?_
  rw [integral_const_mul]
  rw [lpNorm_one_eq_integral_norm h.1] at h'
  have ht := (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans h')
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  simpa [Fin.prod_univ_three,f,q,hw',lpNorm_fun_abs hu.1] using ht

theorem cancel (hp : 2 < p) (hu : MemLp u (ENNReal.ofReal p) ν)
    (hb : MemLp b (ENNReal.ofReal p) ν) (hv : MemLp v (ENNReal.ofReal p) ν)
    (he : ∀ᵐ x ∂ν, ‖g x‖ ≤ p * (‖u x‖ * b x * ‖v x‖ ^ (p-2)))
    (hi : (∫ x, ‖v x‖ ^ p ∂ν) = -(∫ x, g x ∂ν)) :
    lpNorm v (ENNReal.ofReal p) ν ^ 2 ≤
      p * lpNorm u (ENNReal.ofReal p) ν * lpNorm b (ENNReal.ofReal p) ν := by
  have hp' : 0 < p := by linarith
  have hh : lpNorm v (ENNReal.ofReal p) ν ^ p = ∫ x, ‖v x‖ ^ p ∂ν := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp').ne'
      ENNReal.ofReal_ne_top hv.1,ENNReal.toReal_ofReal hp'.le,
      ← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ hp'.ne',Real.rpow_one]
  rcases (lpNorm_nonneg (f := v) (p := ENNReal.ofReal p) (μ := ν)).eq_or_lt with hz | hz
  · rw [← hz,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg hp'.le lpNorm_nonneg) lpNorm_nonneg
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz (p-2))
  rw [← Real.rpow_two,← Real.rpow_add hz,show 2+(p-2) = p by ring,hh,hi]
  exact (neg_le_abs _).trans ((integral_estimate hp hu hb hv he).trans_eq (by ring))

end Curvature.Exterior.Interior.Interpolation
