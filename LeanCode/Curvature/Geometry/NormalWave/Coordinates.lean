import Curvature.Geometry.MetricTransport.Wave
import Curvature.Geometry.RegularSections

/-!
# Scalar wave operator in arbitrary compatible coordinates

For product coordinates the model carries the product norm, so the
calculation is made for a finite-dimensional normed model. The scalar
has to be smooth only on the chosen open subset.
-/

open Filter Module Set IsManifold Manifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.SmoothMetric
open Chart Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}
    {χ : OpenPartialHomeomorph M E} {f : M → ℝ} {p : M} {U : Set M}

local notation "I" => 𝓘(ℝ,E)

theorem scalarGradient_coords (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) :
    vectorCoords χ (gradient I g f) (χ p) =
      scalarGradient (coefficients χ g) (f ∘ χ.symm) (χ p) := by
  have h := (hg.chart_metric hχ).invertible _ (χ.map_source hp)
  apply h.injective
  rw [scalarGradient,h.self_apply_inverse]
  apply ContinuousLinearMap.ext
  intro u
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq hf hi (χ.left_inv hp)
  rw [mfderiv_eq_fderiv,χ.left_inv hp] at he
  rw [coefficients_apply hχ hp,vectorCoords_apply hχ hp,
    ContinuousLinearEquiv.symm_apply_apply,hg.gradient_pairing,he]
  rfl

theorem wave_inChart (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (ho : IsOpen U) (hu : p ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    hg.wave f p = scalarLaplace (coefficients χ g) (f ∘ χ.symm) (χ p) := by
  letI := FiniteDimensional.complete ℝ E
  let W := χ.target ∩ χ.symm ⁻¹' U
  have hw : IsOpen W := χ.isOpen_inter_preimage_symm ho
  have hx : χ p ∈ W := ⟨χ.map_source hp,by rwa [mem_preimage,χ.left_inv hp]⟩
  have hm := (hg.chart_metric hχ).mono hw (show W ⊆ χ.target from inter_subset_left)
  have hc : ContDiffOn ℝ ∞ (f ∘ χ.symm) W :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left) inter_subset_right)
  have he : vectorCoords χ (gradient I g f) =ᶠ[𝓝 (χ p)]
      scalarGradient (coefficients χ g) (f ∘ χ.symm) := by
    filter_upwards [hw.mem_nhds hx] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy.1
    have hu' : q ∈ U := by
      have hh : χ.symm (χ q) ∈ U := hy.2
      rwa [χ.left_inv hq] at hh
    exact hg.scalarGradient_coords hχ hq ((hf.contMDiffAt (ho.mem_nhds hu')).mdifferentiableAt
      (by simp))
  have hd : ContMDiffAt I (I).tangent ∞ (T% (gradient I g f)) p :=
    (vectorCoords_regularAt_iff hχ hp (by simp)).mp
      (((hm.smooth_scalarGradient hc).contDiffAt (hw.mem_nhds hx)).congr_of_eventuallyEq he)
  let e := (differential hχ hp).toLinearEquiv
  let A := (hg.vectorDerivative (gradient I g f) p).toLinearMap
  let D := ((coefficients χ g (χ p)).inverse.comp
    (scalarHessian (coefficients χ g) (f ∘ χ.symm) (χ p))).toLinearMap
  have ht (u) : e (A u) = D (e u) := by
    have H := hg.vectorDerivative_inChart hχ hp (hd.mdifferentiableAt (by simp)) u
    rw [← vectorCoords_apply hχ hp,he.fderiv_eq (𝕜 := ℝ),he.eq_of_nhds] at H
    exact H.trans (hm.scalarGradient_deriv hc hx _)
  have hc' : e.conj A = D := by
    ext v
    rw [LinearEquiv.conj_apply_apply,ht,e.apply_symm_apply]
  exact (LinearMap.trace_conj' A e).symm.trans (congrArg (LinearMap.trace ℝ E) hc')

end Curvature.SmoothMetric
