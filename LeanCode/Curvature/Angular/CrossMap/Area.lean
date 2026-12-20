import Curvature.Angular.CrossMap.Charts

/-!
# Change of variables on the two-sphere

The smoothness used for the integration rules of Lemma 90.30 is only
forward $C^1$ regularity. Measurability of the inverse makes images of
Borel sets Borel. Two stereographic patches suffice, one for the omitted
pole and one for its complement.
-/

open MeasureTheory Metric Set
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Curvature.Angular

variable {M : Sphere ≃ᵐ Sphere}

/-- Compare the two chart densities over exactly the same preimage. -/
theorem roundJacobian_patch (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M) (v : Sphere)
    {C : Set Sphere} (hC : MeasurableSet C) (hsub : C ⊆ {v}ᶜ) :
    σ (M '' C) = σ.withDensity (fun z => ENNReal.ofReal (roundJacobian M z)) C := by
  let u := sphereParam v
  have hu := sphereParam_smooth v
  have hi := sphereParam_injective v
  have hr : MeasurableSet (range u) := by
    rw [show range u = _ from sphereParam_range v]
    exact (measurableSet_singleton v).compl
  have hs : C ⊆ range u := (sphereParam_range v).symm ▸ hsub
  have hs' : M '' C ⊆ range (M ∘ u) := by
    rw [range_comp]
    exact image_mono hs
  have hm := (continuous_roundJacobian hM).measurable.ennreal_ofReal
  rw [sphere_patch_density (hM.comp hu) (M.injective.comp hi)
    (M.measurableSet_image.mpr hC) hs', preimage_comp, preimage_image_eq _ M.injective,
    withDensity_apply _ hC, lintegral_sphere_patch hu hi hr hC hs hm]
  apply lintegral_congr
  intro y
  rw [chartDensity_comp hM hu, ENNReal.ofReal_mul (roundJacobian_nonneg _ _), mul_comm]

/-- Borel image identity, with the Jacobian on the original sphere. -/
theorem roundJacobian_image (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M)
    {C : Set Sphere} (hC : MeasurableSet C) :
    σ (M '' C) = σ.withDensity (fun z => ENNReal.ofReal (roundJacobian M z)) C := by
  obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space))).mpr zero_le_one
  let v : Sphere := ⟨w, hw⟩
  have hv := measurableSet_singleton v
  have hsub : C ∩ {v} ⊆ {-v}ᶜ :=
    inter_subset_right.trans (singleton_subset_iff.mpr (ne_neg_of_mem_unit_sphere ℝ v))
  rw [← measure_inter_add_sdiff (M '' C) (M.measurableSet_image.mpr hv),
    ← image_inter M.injective, ← image_sdiff M.injective,
    roundJacobian_patch hM (-v) (hC.inter hv) hsub,
    roundJacobian_patch hM v (hC.diff hv) (sdiff_subset_compl C _), measure_inter_add_sdiff C hv]

/-- Pushforward identity in the form needed for the transported angular mask. -/
theorem roundJacobian_preserving (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M) :
    MeasurePreserving M (σ.withDensity (fun z => ENNReal.ofReal (roundJacobian M z))) σ := by
  refine ⟨M.measurable, Measure.ext fun C hC => ?_⟩
  rw [M.map_apply, ← roundJacobian_image hM (M.measurable hC), M.image_preimage]

/-- The nonnegative rule, which permits infinite integrals. -/
theorem lintegral_roundJacobian (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M)
    {g : Sphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂σ) = ∫⁻ z, g (M z) * ENNReal.ofReal (roundJacobian M z) ∂σ := by
  rw [← (roundJacobian_preserving hM).lintegral_comp hg,
    lintegral_withDensity_eq_lintegral_mul σ (continuous_roundJacobian hM).measurable.ennreal_ofReal
      (show Measurable (fun z => g (M z)) from hg.comp M.measurable)]
  exact lintegral_congr fun z => mul_comm _ _

/-- Absolute integrability and equality for the complex-valued rule. -/
theorem integral_roundJacobian (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M)
    {g : Sphere → ℂ} (hg : Integrable g σ) :
    Integrable (fun z => roundJacobian M z • g (M z)) σ ∧
      (∫ z, g z ∂σ) = ∫ z, roundJacobian M z • g (M z) ∂σ := by
  have hm := (continuous_roundJacobian hM).measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂σ, ENNReal.ofReal (roundJacobian M z) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hp := roundJacobian_preserving hM
  constructor
  · have hi := hp.integrable_comp_of_integrable hg
    rw [integrable_withDensity_iff_integrable_smul' hm ht] at hi
    simpa only [ENNReal.toReal_ofReal (roundJacobian_nonneg _ _), Function.comp_apply] using hi
  · rw [← hp.integral_comp M.measurableEmbedding g,
      integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [ENNReal.toReal_ofReal (roundJacobian_nonneg _ _)]

end Curvature.Angular
