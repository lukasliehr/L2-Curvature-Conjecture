import Curvature.Green.LogLapse.Bochner.Trace
import Curvature.Harmonic.RestrictedRicci

/-!
# Scalar operations on the open chart region

Step 2 of `st:global-maximal:lapse-W2`. Restriction leaves the
differential length and Laplacian unchanged. Compact supports are
required to lie in the open region before we restrict the test.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X volumeMeasure laplacian restrict_riemannian restrictMetric)
open Atlas Chart

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] (U : Opens M) {a : M → ℝ}

theorem compact_restrict [T2Space M] (ha : HasCompactSupport a) (hs : tsupport a ⊆ U) :
    HasCompactSupport (a ∘ (Subtype.val : U → M)) := by
  have hc : IsCompact ((Subtype.val : U → M) ⁻¹' tsupport a) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
    · exact ha
    · exact fun x hx => ⟨⟨x,hs hx⟩,rfl⟩
  refine hc.of_isClosed_subset (isClosed_tsupport _) ?_
  exact closure_minimal (fun x hx => subset_closure (show a x.val ≠ 0 from hx))
    ((isClosed_tsupport _).preimage continuous_subtype_val)

variable [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

omit [IsManifold I ∞ M] in
theorem smooth_restrict (ha : ContMDiff I 𝓘(ℝ) ∞ a) :
    ContMDiff I 𝓘(ℝ) ∞ (a ∘ (Subtype.val : U → M)) :=
  ha.comp contMDiff_subtype_val

theorem norm_restrict (ha : ContMDiff I 𝓘(ℝ) ∞ a) (x : U) :
    (restrict_riemannian hg U).differentialNorm (a ∘ Subtype.val) x =
      hg.differentialNorm a x.val := by
  apply (sq_eq_sq₀ ((restrict_riemannian hg U).differentialNorm_nonneg _ _)
    (hg.differentialNorm_nonneg _ _)).mp
  change z (restrict_riemannian hg U) _ _ ^ 2 = z hg _ _ ^ 2
  rw [← f_eq,← f_eq]
  have hi : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hd := mfderiv_comp x (ha.mdifferentiable (by simp) x.val)
    (hi.mdifferentiable (by simp) x)
  rw [Harmonic.inclusion_derivative] at hd
  have he : mvfderiv I (a ∘ (Subtype.val : U → M)) x = mvfderiv I a x.val := hd
  unfold f gradient
  rw [he]
  rfl

theorem laplace_restrict (ha : ContMDiff I 𝓘(ℝ) ∞ a) (x : U) :
    laplacian (restrict_riemannian hg U) (a ∘ Subtype.val) x = laplacian hg a x.val := by
  let χ := chartAt X x
  let ξ := chartAt X x.val
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) x
  have hξ := chart_mem_maximalAtlas («I» := I) (n := ∞) x.val
  have hs : ∀ y ∈ χ.source, y.val ∈ ξ.source := by
    intro y hy
    change y ∈ (chartAt X x).source at hy
    rw [Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source] at hy
    exact hy
  have ht := χ.open_target.mem_nhds (χ.map_source (mem_chart_source X x))
  have hm : coefficients χ (restrictMetric U g) =ᶠ[𝓝 (χ x)] coefficients ξ g := by
    filter_upwards [ht] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
    exact Harmonic.inclusion_coefficients U hχ hq hξ (hs q hq) (fun _ _ => rfl)
  have he : (a ∘ (Subtype.val : U → M)) ∘ χ.symm =ᶠ[𝓝 (χ x)] a ∘ ξ.symm := by
    filter_upwards [ht] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
    change a ((χ.symm (χ q)).val) = a (ξ.symm (ξ q.val))
    rw [χ.left_inv hq,ξ.left_inv (hs q hq)]
  rw [laplacian,laplacian,Bochner.laplace_inChart (restrict_riemannian hg U).toSmoothMetric
    hχ (mem_chart_source X x) (smooth_restrict U ha),
    Bochner.laplace_inChart hg.toSmoothMetric hξ (mem_chart_source X x.val) ha]
  have hd := he.fderiv (𝕜 := ℝ)
  rw [scalarLaplace,metricTrace,scalarHessian,oneFormD,christoffel,hm.eq_of_nhds,
    hm.fderiv_eq (𝕜 := ℝ),hd.eq_of_nhds,hd.fderiv_eq (𝕜 := ℝ)]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem volume_restrict :
    volumeMeasure (restrict_riemannian hg U) univ = volumeMeasure hg U := by
  rw [Harmonic.volume_image,image_univ,Subtype.range_coe]

theorem norm_open (a : M → ℝ) (p : ℝ≥0∞) :
    eLpNorm (a ∘ (Subtype.val : U → M)) p (volumeMeasure (restrict_riemannian hg U)) =
      eLpNorm a p ((volumeMeasure hg).restrict U) := by
  have he := Harmonic.volume_pushforward hg U univ
  rw [Measure.restrict_univ,image_univ,Subtype.range_coe] at he
  have hm : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  rw [← he,hm.eLpNorm_map_measure]

end Curvature.Green.LogLapse
