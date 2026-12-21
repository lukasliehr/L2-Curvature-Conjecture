import Curvature.Angular.CrossMap.Jacobian
import Curvature.Geometry.MetricDefinitions.SpatialMeasure
import Curvature.Measure.Divergence.Integral

/-!
# The angular measure is induced metric volume

For `sc:coarea:polar`, compute the metric in an arbitrary smooth
parametrization of the unit sphere. Its density agrees with the surface
Jacobian used to identify the polar measure.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Curvature.Coarea.Polar

open Angular

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The pullback of the Euclidean metric by the inclusion. -/
def roundMetric : BilinearField (𝓡 2) Sphere :=
  inducedField (𝓡 2) 𝓘(ℝ, Space) (Subtype.val : Sphere → Space) (euclideanField Space)

theorem round_riemannian : IsRiemannian (𝓡 2) roundMetric := by
  have hp (x : Space) (v : TangentSpace 𝓘(ℝ, Space) x) (hv : v ≠ 0) :
      0 < euclideanField Space x v v := by
    change 0 < @inner ℝ Space _ v v
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Space) ∞ (Subtype.val : Sphere → Space) :=
    contMDiff_coe_sphere
  exact ⟨smooth_inducedField euclideanField_smooth (hc.mdifferentiable (by simp))
      (chartExtensions_of_smooth hc)
      (inducedField_nondegenerate_of_positive hp (mfderiv_coe_sphere_injective (n := 2))),
    fun x v hv => hp _ _ ((map_ne_zero_iff _ (mfderiv_coe_sphere_injective (n := 2) x)).mpr hv)⟩

variable {χ : OpenPartialHomeomorph Sphere P}

theorem round_coefficients (hχ : χ ∈ maximalAtlas (𝓡 2) ∞ Sphere) {y : P}
    (hy : y ∈ χ.target) (u v : P) :
    Atlas.coefficients χ roundMetric y u v =
      ⟪fderiv ℝ (fun x => (χ.symm x : Space)) y u,
        fderiv ℝ (fun x => (χ.symm x : Space)) y v⟫ := by
  have hd := ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mdifferentiableOn
    (by simp)).mdifferentiableAt (χ.open_target.mem_nhds hy)
  have he := mfderiv_comp y
    ((contMDiff_coe_sphere (n := 2) (m := ∞) (E := Space)).mdifferentiable (by simp)
      (χ.symm y)) hd
  rw [mfderiv_eq_fderiv] at he
  change _ = ⟪fderiv ℝ (Subtype.val ∘ χ.symm) y u, fderiv ℝ (Subtype.val ∘ χ.symm) y v⟫
  rw [he]
  rfl

theorem round_density (hχ : χ ∈ maximalAtlas (𝓡 2) ∞ Sphere) {y : P}
    (hy : y ∈ χ.target) :
    (MetricCoordinates.fromAtlas hχ).density b roundMetric y =
      surfaceJacobian (fderiv ℝ (fun x => (χ.symm x : Space)) y) := by
  rw [round_riemannian.chart_density _ _ hy, MetricCoordinates.fromAtlas_form hχ _ hy,
    surfaceJacobian]
  congr 2
  ext i j
  rw [Chart.gram_apply, Matrix.gram_apply, round_coefficients hχ hy]
  rfl

theorem round_volume : round_riemannian.volumeMeasure b = σ := by
  apply measure_ext_of_open_cover (fun p : Sphere => (chartAt P p).open_source)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_chart_source P x⟩)
  intro p A hA hs
  let χ := chartAt P p
  have hχ : χ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas p
  have hc : ContDiffOn ℝ 1 (fun y => (χ.symm y : Space)) χ.target :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_coe_sphere (n := 2)).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hχ) |>.of_le (by simp))
  have hi : A ⊆ χ.symm '' χ.target := by
    erw [χ.symm.image_source_eq_target]
    exact hs
  rw [round_riemannian.volumeMeasure_chart _ (MetricCoordinates.fromAtlas hχ) hA hs,
    σ, sphere_chart_density space_finrank_three.out χ.open_target χ.symm.injOn hc hA hi]
  change (∫⁻ y in χ '' A, ENNReal.ofReal
    ((MetricCoordinates.fromAtlas hχ).density b roundMetric y)) = _
  rw [χ.image_eq_target_inter_inv_preimage hs]
  apply lintegral_congr_ae
  filter_upwards [(ae_restrict_mem χ.open_target.measurableSet).filter_mono
    (ae_mono (Measure.restrict_mono_set _ inter_subset_left))] with y hy
  exact congrArg ENNReal.ofReal (round_density hχ hy)

theorem round_mass :
    round_riemannian.volumeMeasure b univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [round_volume, sphere_mass_ennreal]

end Curvature.Coarea.Polar
