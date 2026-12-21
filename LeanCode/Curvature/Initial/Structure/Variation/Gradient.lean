import Curvature.Initial.Structure.Variation.Basic

/-!
# Joint regularity of the gradient in a moving level family

Lemma 49.12 (`st:initial-angular:C-lemma`). Use an ambient chart to compute
spatial derivatives before restricting to a fixed base point.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Variation

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {J : Set ℝ} {u : M × ℝ → ℝ}
    {p : M} {t : ℝ} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "L" => 𝓘(ℝ,ℝ)

open Atlas
variable (D : Family g U J u) {χ : OpenPartialHomeomorph M V}

def region (χ : OpenPartialHomeomorph M V) (U : Set M) (J : Set ℝ) :=
  (χ.target ∩ χ.symm ⁻¹' U) ×ˢ J

include D in
omit [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem Family.region_open (χ : OpenPartialHomeomorph M V) : IsOpen (region χ U J) :=
  (χ.isOpen_inter_preimage_symm D.spatial).prod D.time

include D in
omit [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem Family.chart_scalar (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (fun z : V × ℝ => u (χ.symm z.1,z.2)) (region χ U J) := by
  have he : ContMDiffOn 𝓘(ℝ,V × ℝ) (ModelWithCorners.prod I L) ∞
      (fun z : V × ℝ => (χ.symm z.1,z.2)) (region χ U J) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).comp contDiff_fst.contMDiff.contMDiffOn
      (fun _ hz => hz.1.1)).prodMk contDiff_snd.contMDiff.contMDiffOn
  exact contMDiffOn_iff_contDiffOn.mp (D.smooth.comp he fun _ hz => ⟨hz.1.2,hz.2⟩)

omit [FiniteDimensional ℝ V] in
theorem space_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V × ℝ → E} {W : Set (V × ℝ)} (hw : IsOpen W) (hf : ContDiffOn ℝ ∞ F W) :
    ContDiffOn ℝ ∞ (fun z : V × ℝ => fderiv ℝ (fun x => F (x,z.2)) z.1) W := by
  refine ((hf.fderiv_of_isOpen hw (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inl ℝ V ℝ))).congr ?_
  intro z hz
  exact (((hf.contDiffAt (hw.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left z.1 z.2)).fderiv

include D in
theorem Family.chart_gradient (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (fun z : V × ℝ => vectorCoords χ (gradient I g (slice u z.2)) z.1)
      (region χ U J) := by
  letI := FiniteDimensional.complete ℝ V
  have hi := (D.metric.toSmoothMetric.chart_metric hχ).smooth_inverse.comp
    (contDiffOn_fst (s := region χ U J)) (fun _ hz => hz.1.1)
  have hc := space_derivative (D.region_open χ) (D.chart_scalar hχ)
  refine (hi.clm_apply hc).congr ?_
  rintro ⟨y,s⟩ ⟨⟨hy,hU⟩,hs⟩
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  have hu : x ∈ U := by
    change χ.symm (χ x) ∈ U at hU
    rwa [χ.left_inv hx] at hU
  have H := (D.metric.toSmoothMetric.chart_metric hχ).invertible _ (χ.map_source hx)
  apply H.injective
  change coefficients χ g (χ x) (vectorCoords χ (gradient I g (slice u s)) (χ x)) =
    coefficients χ g (χ x) ((coefficients χ g (χ x)).inverse
      (fderiv ℝ (slice u s ∘ χ.symm) (χ x)))
  rw [H.self_apply_inverse]
  have hD := ((D.data hs).smooth.contMDiffAt (D.spatial.mem_nhds hu)).mdifferentiableAt (by simp)
  have hχ' := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq hD hχ' (χ.left_inv hx)
  rw [mfderiv_eq_fderiv,χ.left_inv hx] at he
  ext v
  rw [coefficients_apply hχ hx,vectorCoords_apply hχ hx,
    ContinuousLinearEquiv.symm_apply_apply,D.metric.gradient_pairing,he]
  rfl

end Curvature.Initial.LocalLevels.Variation
