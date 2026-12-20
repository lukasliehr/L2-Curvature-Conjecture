import Curvature.Wave.Background.Integration
import Curvature.Measure.Affine

/-!
# Linear changes of variables on Borel sets

Lemma 24.1 (`st:xb-026:linear-substitution`). The Jacobian formula is
applied to the restrictions. The two integral identities permit arbitrary
functions, with Bochner integrals understood in the totalized convention.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal

namespace Curvature.Extension.Ball

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (L : V ≃L[ℝ] V) {A : Set V}

theorem linear_substitution [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : MeasurableSet A) (g : V → ℝ≥0∞) (h : V → E) :
    let c := |L.toLinearEquiv.toLinearMap.det|
    0 < c ∧ MeasurableSet (L '' A) ∧
    (∫⁻ y in L '' A, g y ∂μ) = ENNReal.ofReal c * (∫⁻ x in A, g (L x) ∂μ) ∧
    (IntegrableOn h (L '' A) μ ↔ IntegrableOn (h ∘ L) A μ) ∧
    (∫ y in L '' A, h y ∂μ) = c • ∫ x in A, h (L x) ∂μ := by
  let c := |L.toLinearEquiv.toLinearMap.det|
  have hc : 0 < c := inv_pos.mp (affine_factor_pos L.toLinearEquiv)
  obtain ⟨hm, he, hi, hb⟩ := Wave.jacobian_substitution (Φ := L) μ ha L.injective.injOn
    (A := fun _ => L.toContinuousLinearMap) (fun _ _ => L.hasFDerivAt.hasFDerivWithinAt) g h
  refine ⟨hc, hm, he.trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top), hi.trans ?_,
    hb.trans (integral_smul c _)⟩
  change Integrable (c • (h ∘ L)) (μ.restrict A) ↔ _
  exact ⟨fun h' => by simpa only [IntegrableOn, inv_smul_smul₀ hc.ne'] using h'.smul c⁻¹,
    fun h' => h'.smul c⟩

theorem linear_substitution_ae (ha : MeasurableSet A) {f g : V → E}
    (h : f =ᵐ[μ.restrict (L '' A)] g) : f ∘ L =ᵐ[μ.restrict A] g ∘ L := by
  have hm : MeasurableSet (L '' A) := L.toHomeomorph.measurableEmbedding.measurableSet_image' ha
  let D := {y | f y ≠ g y}
  have hz : μ (D ∩ L '' A) = 0 := by
    rw [← Measure.restrict_apply' hm]
    exact ae_iff.mp h
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' ha]
  change μ (L ⁻¹' D ∩ A) = 0
  rw [← preimage_image_eq A L.injective, ← preimage_inter,
    Measure.addHaar_preimage_continuousLinearEquiv, hz, mul_zero]

end Curvature.Extension.Ball
