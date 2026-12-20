import Curvature.Tensor.Derivative.Field

/-!
# Regularity of the mixed derivative

Work directly with the regularity of each component on a chart overlap.
This avoids placing a normed-space instance on an arbitrary tangent fibre.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    {U : Set M} {F : Field E M r s} {X : TangentField E M} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

theorem covarAt_smooth (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hU : IsOpen U) (hF : RegularOn b ∞ F U) {v : E → E}
    (hv : ContDiffOn ℝ ∞ v (χ.target ∩ χ.symm ⁻¹' U)) (I : Fin r → ι) (J : Fin s → ι) :
    ContDiffOn ℝ ∞ (fun x => covarAt b g χ F x (v x) I J) (χ.target ∩ χ.symm ⁻¹' U) := by
  let W := χ.target ∩ χ.symm ⁻¹' U
  have ho : IsOpen W := χ.isOpen_inter_preimage_symm hU
  have hΓ := ((hg.chart_metric hχ).smooth_christoffel.mono (show W ⊆ χ.target from inter_subset_left))
  have hs (i j : ι) : ContDiffOn ℝ ∞
      (fun x => b.dualBasis i (christoffel (coefficients χ g) x (v x) (b j))) W :=
    (b.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hΓ.clm_apply hv).clm_apply contDiffOn_const)
  simp_rw [covarAt_apply]
  refine ContDiffOn.sub (ContDiffOn.add ?_ ?_) ?_
  · exact ((hF χ hχ I J).fderiv_of_isOpen ho (by simp)).clm_apply hv
  · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hs _ _).mul (hF χ hχ _ _)
  · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hs _ _).mul (hF χ hχ _ _)

theorem smooth_covAlong (hg : SmoothMetric I₀ g) (hU : IsOpen U)
    (hX : SmoothOn X U) (hF : RegularOn b ∞ F U) :
    RegularOn b ∞ (covAlong b hg X F) U := by
  intro χ hχ I J
  apply (covarAt_smooth hg hχ hU hF (vectorCoords_regularOn hχ (by simp) hU hX) I J).congr
  intro z hz
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hz.1
  have hu : p ∈ U := by
    have H : χ.symm (χ p) ∈ U := hz.2
    rwa [χ.left_inv hp] at H
  exact covAlong_inChart hg hχ hp hU hu hF X I J

theorem smooth_covariantDerivative (hg : SmoothMetric I₀ g) (hU : IsOpen U)
    (hF : RegularOn b ∞ F U) :
    RegularOn b ∞ (covariantDerivative b hg F) U := by
  intro χ hχ I J
  apply (covarAt_smooth hg hχ hU hF (v := fun _ => b (J 0)) contDiffOn_const I (Fin.tail J)).congr
  intro z hz
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hz.1
  have hu : p ∈ U := by
    have H : χ.symm (χ p) ∈ U := hz.2
    rwa [χ.left_inv hp] at H
  exact covariantDerivative_inChart hg hχ hp hU hu hF I J

theorem covAlong_congr (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g)
    {G : Field E M r s} {Y : TangentField E M} (hU : IsOpen U) (hp : p ∈ U)
    (he : ∀ q ∈ U, F q = G q) (hv : X p = Y p) :
    covAlong b hg X F p = covAlong b hg Y G p := by
  let χ := chartAt E p
  have ha := mem_chart_source E p
  have hx : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
    ⟨χ.map_source ha, show χ.symm (χ p) ∈ U by rwa [χ.left_inv ha]⟩
  have h (I : Fin r → ι) (J : Fin s → ι) :
      inChart b χ F I J =ᶠ[𝓝 (χ p)] inChart b χ G I J := by
    filter_upwards [(χ.isOpen_inter_preimage_symm hU).mem_nhds hx] with z hz
    unfold inChart
    rw [he _ hz.2]
  unfold covAlong covAt
  rw [hv]
  congr 1
  funext ij
  change covarAt b g χ F (χ p) _ _ _ = covarAt b g χ G (χ p) _ _ _
  simp only [covarAt_apply, fun i j => (h i j).eq_of_nhds, fun i j => (h i j).fderiv_eq (𝕜 := ℝ)]

end Curvature.Tensor
