import Curvature.Sobolev.Threshold
import Curvature.Sobolev.RealSpace

/-!
# Interpolation with the exact Fourier weight

For `st:fm004-1:weighted-interpolation` and `sc:fourier:embedding` (c),
both endpoints use the same unweighted frequency representative. The
equalities at zero and one are taken before applying Hölder, so a
zero norm at either endpoint causes no division issue.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Curvature.Sobolev

variable {s₀ s₁ θ : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

def blend (s₀ s₁ θ : ℝ) : ℝ := (1 - θ) * s₀ + θ * s₁

theorem blend_le_max (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    blend s₀ s₁ θ ≤ max s₀ s₁ := by
  unfold blend
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ s₁) (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left (le_max_right s₀ _) h0)).trans_eq (by ring)

private theorem holder_exponents (h0 : 0 < θ) (h1 : θ < 1) :
    ENNReal.HolderTriple (ENNReal.ofReal (2 / (1 - θ))) (ENNReal.ofReal (2 / θ)) 2 := by
  have he : Real.HolderTriple (2 / (1 - θ)) (2 / θ) 2 := by
    refine ⟨?_, by positivity, by positivity⟩
    rw [inv_div, inv_div]
    ring
  simpa only [ENNReal.ofReal_ofNat] using he.ennrealOfReal

private theorem norm_rpow_factor {q : ℝ} (hq : 0 < q) (f : Domain d → E) :
    eLpNorm (fun x ↦ ‖f x‖ ^ q) (ENNReal.ofReal (2 / q)) volume =
      eLpNorm f 2 volume ^ q := by
  rw [eLpNorm_norm_rpow f hq, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / q),
    div_mul_cancel₀ _ hq.ne', ENNReal.ofReal_ofNat]

section Functions
variable [NormedSpace ℝ E]

/-- Multiplication by the frequency weight at a prescribed real order. -/
def weighted (s : ℝ) (h : Domain d → E) (ξ : Domain d) : E := weight ξ ^ s • h ξ

theorem weighted_measurable (s : ℝ) {h : Domain d → E} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (weighted s h) volume :=
  (weight_pow_growth s).1.continuous.aestronglyMeasurable.smul hh

theorem weighted_norm_blend (h : Domain d → E) (s₀ s₁ : ℝ) (h0 : 0 < θ) (h1 : θ < 1)
    (ξ : Domain d) :
    ‖weighted (blend s₀ s₁ θ) h ξ‖ =
      ‖weighted s₀ h ξ‖ ^ (1 - θ) * ‖weighted s₁ h ξ‖ ^ θ := by
  have hw := weight_pos ξ
  have ha (s : ℝ) : ‖weighted s h ξ‖ = weight ξ ^ s * ‖h ξ‖ := by
    rw [weighted, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hw s).le]
  simp only [ha]
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) (norm_nonneg _),
    ← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le, mul_mul_mul_comm,
    ← Real.rpow_add hw]
  by_cases hz : h ξ = 0
  · simp [hz, Real.zero_rpow h0.ne', Real.zero_rpow (sub_pos.mpr h1).ne']
  · rw [← Real.rpow_add (norm_pos_iff.mpr hz), sub_add_cancel, Real.rpow_one,
      show s₀ * (1 - θ) + s₁ * θ = blend s₀ s₁ θ by unfold blend; ring]

theorem weighted_interpolation {h : Domain d → E}
    (hh : AEStronglyMeasurable h volume) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (ha : MemLp (weighted s₀ h) 2) (hb : MemLp (weighted s₁ h) 2) :
    MemLp (weighted (blend s₀ s₁ θ) h) 2 ∧
    eLpNorm (weighted (blend s₀ s₁ θ) h) 2 volume ≤
      eLpNorm (weighted s₀ h) 2 volume ^ (1 - θ) * eLpNorm (weighted s₁ h) 2 volume ^ θ := by
  have he : eLpNorm (weighted (blend s₀ s₁ θ) h) 2 volume ≤
      eLpNorm (weighted s₀ h) 2 volume ^ (1 - θ) * eLpNorm (weighted s₁ h) 2 volume ^ θ := by
    rcases h0.eq_or_lt with rfl | hp
    · simp [blend]
    rcases h1.eq_or_lt with rfl | hq
    · simp [blend]
    letI := holder_exponents hp hq
    have hu : AEStronglyMeasurable (fun ξ ↦ ‖weighted s₀ h ξ‖ ^ (1 - θ)) volume :=
      (ha.1.norm.aemeasurable.pow_const _).aestronglyMeasurable
    have hv : AEStronglyMeasurable (fun ξ ↦ ‖weighted s₁ h ξ‖ ^ θ) volume :=
      (hb.1.norm.aemeasurable.pow_const _).aestronglyMeasurable
    have hbound := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2 / (1 - θ)))
      (q := ENNReal.ofReal (2 / θ)) (r := 2) hv hu
    rw [norm_rpow_factor (sub_pos.mpr hq), norm_rpow_factor hp] at hbound
    refine (eLpNorm_mono_ae_real (Filter.Eventually.of_forall fun ξ ↦ ?_)).trans hbound
    rw [Pi.smul_apply', smul_eq_mul, weighted_norm_blend h s₀ s₁ hp hq]
  exact ⟨⟨weighted_measurable _ hh, he.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr h1) ha.2.ne)
    (ENNReal.rpow_lt_top_of_nonneg h0 hb.2.ne))⟩, he⟩

theorem weighted_interpolation_real {h : Domain d → E}
    (hh : AEStronglyMeasurable h volume) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (ha : MemLp (weighted s₀ h) 2) (hb : MemLp (weighted s₁ h) 2) :
    ∃ hc : MemLp (weighted (blend s₀ s₁ θ) h) 2,
      ‖hc.toLp _‖ ≤ ‖ha.toLp _‖ ^ (1 - θ) * ‖hb.toLp _‖ ^ θ := by
  obtain ⟨hc, he⟩ := weighted_interpolation hh h0 h1 ha hb
  have hfin := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr h1) ha.2.ne)
    (ENNReal.rpow_lt_top_of_nonneg h0 hb.2.ne)
  refine ⟨hc, ?_⟩
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using
    ENNReal.toReal_mono hfin.ne he

end Functions

namespace Hs
variable [InnerProductSpace ℂ E]

theorem measurable_frequency {s : ℝ} (u : Hs s d E) :
    AEStronglyMeasurable u.frequency volume :=
  (weight_pow_growth (-s)).1.continuous.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable u.stored)

theorem weighted_frequency_ae {s r : ℝ} (h : r ≤ s) (u : Hs s d E) :
    weighted r u.frequency =ᵐ[volume] (lower h u).stored := by
  filter_upwards [frequency_lower h u] with ξ hξ
  rw [weighted, ← hξ, recover]

theorem weighted_frequency_memLp {s r : ℝ} (h : r ≤ s) (u : Hs s d E) :
    MemLp (weighted r u.frequency) 2 :=
  (Lp.memLp _).ae_eq (weighted_frequency_ae h u).symm

theorem weighted_frequency_norm {s r : ℝ} (h : r ≤ s) (u : Hs s d E)
    (hu : MemLp (weighted r u.frequency) 2) :
    ‖hu.toLp _‖ = ‖lower h u‖ := by
  have he : hu.toLp _ = (lower h u).stored := Lp.ext (hu.coeFn_toLp.trans (weighted_frequency_ae h u))
  rw [he]
  rfl

theorem interpolation (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (u : Hs (max s₀ s₁) d E) :
    ‖lower (blend_le_max h0 h1) u‖ ≤
      ‖lower (le_max_left s₀ s₁) u‖ ^ (1 - θ) * ‖lower (le_max_right s₀ s₁) u‖ ^ θ := by
  obtain ⟨hc, he⟩ := weighted_interpolation_real u.measurable_frequency h0 h1
    (weighted_frequency_memLp (le_max_left s₀ s₁) u)
    (weighted_frequency_memLp (le_max_right s₀ s₁) u)
  rw [weighted_frequency_norm (blend_le_max h0 h1) u hc,
    weighted_frequency_norm (le_max_left s₀ s₁) u,
    weighted_frequency_norm (le_max_right s₀ s₁) u] at he
  exact he

omit [InnerProductSpace ℂ E] in
theorem real_interpolation [InnerProductSpace ℝ E]
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (u : realSpace (max s₀ s₁) d E) :
    ‖lower (blend_le_max h0 h1) u.val‖ ≤
      ‖lower (le_max_left s₀ s₁) u.val‖ ^ (1 - θ) * ‖lower (le_max_right s₀ s₁) u.val‖ ^ θ :=
  interpolation h0 h1 u.val

end Hs
end Curvature.Sobolev
