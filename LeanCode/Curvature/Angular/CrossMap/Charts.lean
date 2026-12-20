import Curvature.Angular.CrossMap.Jacobian

/-!
# Continuity and area density on a common parameter domain

The two antipodal stereographic charts are regular on the whole coordinate
plane. This lets us use the same domain for a chart and its composition
with the angular map, including when integrating over a Borel subpatch.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Angular

def sphereParam (v : Sphere) : ChartPlane → Sphere := (stereographic' 2 v).symm

theorem sphereParam_smooth (v : Sphere) :
    ContMDiff 𝓘(ℝ, ChartPlane) (𝓡 2) 1 (sphereParam v) := by
  have hc : ContDiff ℝ 1 (fun y => (sphereParam v y : Space)) :=
    (stereographic_param_regular (n := 2) v).1
  exact hc.contMDiff.codRestrict_sphere (n := 2) (fun y => (sphereParam v y).property)

theorem sphereParam_injective (v : Sphere) : Function.Injective (sphereParam v) := by
  have h := (stereographic' 2 v).symm.injOn
  simpa [sphereParam, injOn_univ] using h

theorem sphereParam_range (v : Sphere) : range (sphereParam v) = {v}ᶜ := by
  simpa [sphereParam] using (stereographic' 2 v).symm.image_source_eq_target

theorem sphereParam_density_pos (v : Sphere) (y : ChartPlane) :
    0 < chartDensity (sphereParam v) y :=
  surfaceJacobian_pos ((stereographic_param_regular (n := 2) v).2 y)

variable {M : Sphere → Sphere}

theorem roundJacobian_chart (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M) (v : Sphere) :
    roundJacobian M ∘ sphereParam v =
      fun y => chartDensity (M ∘ sphereParam v) y / chartDensity (sphereParam v) y := by
  funext y
  exact (eq_div_iff (sphereParam_density_pos v y).ne').mpr
    (chartDensity_comp hM (sphereParam_smooth v) y).symm

/-- Continuity uses the quotient of two chart densities. No moving
orthonormal basis needs to be chosen. -/
theorem continuous_roundJacobian (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M) :
    Continuous (roundJacobian M) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let c := stereographic' 2 (-z)
  have hz : z ∈ c.source := by
    rw [show c.source = _ from stereographic'_source (-z), mem_compl_singleton_iff]
    exact ne_neg_of_mem_unit_sphere ℝ z
  have hc : Continuous (roundJacobian M ∘ sphereParam (-z)) := by
    rw [roundJacobian_chart hM]
    have hu := sphereParam_smooth (-z)
    exact (chartDensity_continuous (hM.comp hu)).div (chartDensity_continuous hu)
      fun y => (sphereParam_density_pos _ y).ne'
  apply (hc.continuousAt.comp (c.continuousAt hz)).congr
  exact (c.eventually_left_inverse hz).mono fun y hy => congrArg (roundJacobian M) hy

variable {u : ChartPlane → Sphere}

theorem sphere_patch_density (hu : ContMDiff 𝓘(ℝ, ChartPlane) (𝓡 2) 1 u)
    (hi : Function.Injective u) {C : Set Sphere} (hC : MeasurableSet C) (hsub : C ⊆ range u) :
    σ C = ∫⁻ y in u ⁻¹' C, ENNReal.ofReal (chartDensity u y) := by
  have hc : ContDiff ℝ 1 (fun y => (u y : Space)) := (contMDiff_coe_sphere.comp hu).contDiff
  have hs : C ⊆ u '' univ := by rwa [image_univ]
  rw [sphere_chart_density (n := 2) space_finrank_three.out isOpen_univ hi.injOn hc.contDiffOn
    hC hs, univ_inter]
  rfl

/-- Pushforward of the area density to the parametrized patch. -/
theorem chartDensity_map (hu : ContMDiff 𝓘(ℝ, ChartPlane) (𝓡 2) 1 u)
    (hi : Function.Injective u) (hr : MeasurableSet (range u)) :
    Measure.map u (volume.withDensity (fun y => ENNReal.ofReal (chartDensity u y))) =
      σ.restrict (range u) := by
  ext C hC
  have hm := hu.continuous.measurable
  rw [Measure.map_apply hm hC, withDensity_apply _ (hm hC), Measure.restrict_apply hC,
    sphere_patch_density hu hi (hC.inter hr) inter_subset_right,
    preimage_inter, preimage_range, inter_univ]

/-- Pull a nonnegative test function on a Borel subpatch into coordinates. -/
theorem lintegral_sphere_patch (hu : ContMDiff 𝓘(ℝ, ChartPlane) (𝓡 2) 1 u)
    (hi : Function.Injective u) (hr : MeasurableSet (range u))
    {C : Set Sphere} (hC : MeasurableSet C) (hsub : C ⊆ range u)
    {g : Sphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in C, g z ∂σ) =
      ∫⁻ y in u ⁻¹' C, ENNReal.ofReal (chartDensity u y) * g (u y) := by
  have hm := hu.continuous.measurable
  rw [← Measure.restrict_restrict_of_subset hsub, ← chartDensity_map hu hi hr,
    Measure.restrict_map hm hC, lintegral_map hg hm, restrict_withDensity (hm hC)]
  exact lintegral_withDensity_eq_lintegral_mul (volume.restrict (u ⁻¹' C))
    (chartDensity_continuous hu).measurable.ennreal_ofReal (hg.comp hm)

end Curvature.Angular
