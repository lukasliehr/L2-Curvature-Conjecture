import Curvature.Geometry.InclusionScaling.Basic

/-!
# Rescaling the geometric second form

For `st:fd008-1:second-form`, the ambient connection is unchanged on
the actual chart image, including a face. In the first term of the
covariant derivative the normal components are differentiated on the
source. Thus the same factor r multiplies both terms.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface.Spacelike

open Chart DivCurl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {r : ℝ} (h : Spacelike (E := E) g j T o)

local notation "I" => 𝓘(ℝ, E)

theorem derivative_scale (hr : 0 < r) (p : M) (u : TangentSpace I p) :
    derivativeAlong I J (h.rescale hr).ambient.toSmoothMetric j (r • T) p u =
      r • derivativeAlong I J h.ambient.toSmoothMetric j T p u := by
  let A (q : M) := chartD J (j p) (j q) (T q)
  have hc : MDifferentiableAt I 𝓘(ℝ, F) A p :=
    ((h.normal_smooth (j p)).contMDiffAt
      (h.smooth.continuous.continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds' (mem_extChartAt_source (j p))))).mdifferentiableAt (by simp)
  have hd : mfderiv I 𝓘(ℝ, F) (fun q => r • A q) p =
      r • mfderiv I 𝓘(ℝ, F) A p := by
    let L := r • ContinuousLinearMap.id ℝ F
    change mfderiv I 𝓘(ℝ, F) (L ∘ A) p = _
    rw [mfderiv_comp _ (L.differentiableAt.mdifferentiableAt) hc,
      mfderiv_eq_fderiv,L.fderiv]
    rfl
  obtain ⟨_,h₁⟩ := h.ambient.representative_spec (j p)
  obtain ⟨_,h₂⟩ := (h.rescale hr).ambient.representative_spec (j p)
  have hΓ := sameConnection_scale g (by positivity : 0 < (r^2)⁻¹) h₁ h₂
  have he : (fun x => chartD J (j p) (j x) (r • T x)) = fun q => r • A q :=
    funext fun _ => map_smul _ _ _
  let d (Z : M → F) : TangentSpace I p →L[ℝ] F := mfderiv I 𝓘(ℝ, F) Z p
  have hd' : d (fun x => chartD J (j p) (j x) (r • T x)) = r • d A := by
    rw [he]
    exact hd
  unfold d A at hd'
  simp only [derivativeAlong,Pi.smul_apply,map_smul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,add_apply,smul_apply,← hΓ]
  erw [hd',smul_apply,← smul_add,map_smul]

theorem second_scale (hr : 0 < r) : (h.rescale hr).k = r⁻¹ • h.k := by
  funext p
  ext u v
  rw [Pi.smul_apply,smul_apply,smul_apply,k_apply,k_apply,h.derivative_scale hr]
  change -((r^2)⁻¹ * g (j p) (r • _) _) = r⁻¹ * -g (j p) _ _
  rw [map_smul,smul_apply,smul_eq_mul]
  field_simp

theorem second_tensor_scale [IsManifold I ∞ M] (hr : 0 < r) :
    Tensor.ofFormField (h.rescale hr).k = r⁻¹ • Tensor.ofFormField h.k := by
  rw [h.second_scale hr]
  funext p
  letI := tangent_finite I p
  apply (Tensor.components (finBasis ℝ (TangentSpace I p)) 0 2).injective
  funext ij
  rw [Tensor.components_eq_evaluate,Tensor.components_eq_evaluate]
  simp only [Tensor.ofFormField,Pi.smul_apply,map_smul,Tensor.ofBilinear_apply]
  rfl

end Curvature.Hypersurface.Spacelike
