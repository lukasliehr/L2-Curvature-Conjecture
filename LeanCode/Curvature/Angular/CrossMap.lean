import Curvature.Angular.Arc.Chords
import Curvature.Angular.CrossMap.Area
import Curvature.Angular.CrossMap.Bounds

/-!
# The full tangent-sphere map

Lemma 90.30 (`st:fd136-3:cross-map`). The smooth and measurable
equivalences have exactly the given forward map. The Jacobian bounds
are available for any valid two-sided chord constant.
-/

open MeasureTheory Set
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Curvature.Angular

variable {M : Sphere → Sphere} {ε : ℝ}

/-- **Lemma 90.30**, in the form used to transport a mask. -/
theorem cross_map (hM : ContMDiff (𝓡 2) (𝓡 2) ∞ M) (he₀ : 0 ≤ ε) (he : ε ≤ 1 / 2400)
    (hd : ∀ z v, (1 - ε) * ‖tangentIncl z v‖ ≤
      ‖tangentIncl (M z) (mfderiv (𝓡 2) (𝓡 2) M z v)‖ ∧
      ‖tangentIncl (M z) (mfderiv (𝓡 2) (𝓡 2) M z v)‖ ≤ (1 + ε) * ‖tangentIncl z v‖) :
    (∃ d : Diffeomorph (𝓡 2) (𝓡 2) Sphere Sphere ∞, ⇑d = M) ∧
    (∀ z w, (16 / 15 : ℝ)⁻¹ * dist z w ≤ dist (M z) (M w) ∧
      dist (M z) (M w) ≤ 16 / 15 * dist z w) ∧
    Continuous (roundJacobian M) ∧
    (∀ K : ℝ, 1 ≤ K →
      (∀ z w, K⁻¹ * dist z w ≤ dist (M z) (M w) ∧ dist (M z) (M w) ≤ K * dist z w) →
      ∀ z, (K ^ 2)⁻¹ ≤ roundJacobian M z ∧ roundJacobian M z ≤ K ^ 2) ∧
    ∃ e : Sphere ≃ᵐ Sphere, ⇑e = M ∧
      MeasurePreserving e (σ.withDensity (fun z => ENNReal.ofReal (roundJacobian M z))) σ := by
  obtain ⟨⟨d, eq⟩, h⟩ := sphere_chords hM he₀ (by linarith) hd
  have hm := hM.of_le (m := 1) (by simp)
  refine ⟨⟨d, eq⟩, ?_, continuous_roundJacobian hm, fun K hK hk =>
    roundJacobian_bounds hm hK hk, d.toHomeomorph.toMeasurableEquiv, eq, ?_⟩
  · intro z w
    simp only [Subtype.dist_eq, dist_eq_norm]
    have hl : (16 / 15 : ℝ)⁻¹ ≤ 1 - ε := by norm_num; linarith
    have hu : 1 + ε ≤ 16 / 15 := by linarith
    exact ⟨(mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans (h z w).1,
      (h z w).2.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))⟩
  · subst M
    exact roundJacobian_preserving (M := d.toHomeomorph.toMeasurableEquiv) hm

/-- Distinct-point formulation and both change-of-variables rules of
Lemma 90.30, with an absolute integrability conclusion for the second rule. -/
theorem cross_map_substitution (hM : ContMDiff (𝓡 2) (𝓡 2) ∞ M)
    (he₀ : 0 ≤ ε) (he : ε ≤ 1 / 2400)
    (hd : ∀ z v, (1 - ε) * ‖tangentIncl z v‖ ≤
      ‖tangentIncl (M z) (mfderiv (𝓡 2) (𝓡 2) M z v)‖ ∧
      ‖tangentIncl (M z) (mfderiv (𝓡 2) (𝓡 2) M z v)‖ ≤ (1 + ε) * ‖tangentIncl z v‖) :
    (∀ z w, z ≠ w → dist (M z) (M w) / dist z w ∈ Icc (16 / 15 : ℝ)⁻¹ (16 / 15)) ∧
    (∀ K : ℝ, 1 ≤ K →
      (∀ z w, z ≠ w → dist (M z) (M w) / dist z w ∈ Icc K⁻¹ K) →
      ∀ z, roundJacobian M z ∈ Icc (K ^ 2)⁻¹ (K ^ 2)) ∧
    (∀ g : Sphere → ℝ≥0∞, Measurable g →
      (∫⁻ z, g z ∂σ) = ∫⁻ z, g (M z) * ENNReal.ofReal (roundJacobian M z) ∂σ) ∧
    ∀ g : Sphere → ℂ, Integrable g σ →
      Integrable (fun z => roundJacobian M z • g (M z)) σ ∧
      (∫ z, g z ∂σ) = ∫ z, roundJacobian M z • g (M z) ∂σ := by
  obtain ⟨_, h, _, hj, e, rfl, _⟩ := cross_map hM he₀ he hd
  have hm := hM.of_le (m := 1) (by simp)
  exact ⟨(chord_bounds_iff e _).mp h, fun K hK hk => hj K hK ((chord_bounds_iff e K).mpr hk),
    fun _ hg => lintegral_roundJacobian hm hg, fun _ hg => integral_roundJacobian hm hg⟩

end Curvature.Angular
