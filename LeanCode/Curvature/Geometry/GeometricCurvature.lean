import Curvature.Geometry.ConnectionCoordinates

/-!
# Curvature as a commutator on manifold fields

Part 2, `st:geometry:curvature-def` and `st:geometry:curvature-tensor`.
The argument works locally on every open set. In particular it uses no global
extensions of the fields as smooth fields.
-/

open Filter Module Set IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.SmoothMetric

open Chart Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ ξ : OpenPartialHomeomorph M E} {p : M} {U : Set M}
    {X Y Z : TangentField E M} {g : BilinearField 𝓘(ℝ, E) M}

local notation "I" => 𝓘(ℝ, E)

/-- The chosen representative computes the mixed operator in the preferred chart. -/
theorem mixed_preferred (hg : SmoothMetric I g) (p : M) (u v w : TangentSpace I p) :
    chartD I p p (hg.mixed p u v w) =
      curvatureOp (christoffel (coefficients (chartAt E p) g)) (chartAt E p p)
        (chartD I p p u) (chartD I p p v) (chartD I p p w) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨U, A⟩ := hg.representative_spec p
  have hp := mem_extChartAt_source («I» := I) p
  have ht := mem_extChartAt_target («I» := I) p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  let L := (extChartAt I p).target ∩ U
  have hx : extChartAt I p p ∈ L := ⟨ht, A.mem⟩
  have hL : L ⊆ (chartAt E p).target := by
    intro z hz
    have H := hz.1
    rw [extChartAt_target] at H
    exact H.1
  have hG : EqOn (hg.representative p) (coefficients (chartAt E p) g) L :=
    fun z hz => (A.agrees hz).trans (chartMetric_eq_coefficients g p (hL hz))
  have HS : UniqueDiffOn ℝ L := (uniqueDiffOn_extChartAt_target p).inter A.metric.isOpen
  have hΓ := A.metric.christoffel_eqOn (hg.chart_metric hχ) HS inter_subset_right hL hG
  have hd := fderiv_eqOn HS A.metric.isOpen (chartAt E p).open_target inter_subset_right hL
    A.metric.smooth_christoffel (hg.chart_metric hχ).smooth_christoffel hΓ
  rw [mixed, (chartD_invertible I hp).self_apply_inverse, curvatureOp_apply, curvatureOp_apply,
    hd hx, hΓ hx]
  rfl

/-- All three inputs and the output transform by the coordinate differential. -/
theorem mixed_inChart (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (u v w : TangentSpace I p) :
    differential hχ hp (hg.mixed p u v w) =
      curvatureOp (christoffel (coefficients χ g)) (χ p)
        (differential hχ hp u) (differential hχ hp v) (differential hχ hp w) := by
  have hξ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hξp := mem_chart_source E p
  have hx : chartAt E p p ∈ (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' χ.source := by
    refine ⟨(chartAt E p).map_source hξp, ?_⟩
    change (chartAt E p).symm (chartAt E p p) ∈ χ.source
    rwa [(chartAt E p).left_inv hξp]
  have H := (hg.chart_pullback hξ hχ).curvatureOp_map hx
    (chartD I p p u) (chartD I p p v) (chartD I p p w)
  have he (z : TangentSpace I p) :
      fderiv ℝ (χ ∘ (chartAt E p).symm) (chartAt E p p) (chartD I p p z) = differential hχ hp z := by
    change fderiv ℝ (χ ∘ (chartAt E p).symm) (chartAt E p p) (differential hξ hξp z) = _
    rw [transition_apply hξ hξp hχ hp, ContinuousLinearEquiv.symm_apply_apply]
  rw [← hg.mixed_preferred, he, he, he, he, Function.comp_apply, (chartAt E p).left_inv hξp] at H
  exact H

theorem four_inChart (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (u v z w : TangentSpace I p) :
    hg.four p u v z w =
      curvatureValue (coefficients χ g) (χ p)
        (differential hχ hp u) (differential hχ hp v) (differential hχ hp z)
        (differential hχ hp w) := by
  rw [hg.lower_mixed, curvatureValue, ← hg.mixed_inChart hχ hp, coefficients_apply hχ hp,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem cov_coords_eventually (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (ho : IsOpen U) (hu : p ∈ U) (hZ : SmoothOn Z U)
    (Y : TangentField E M) :
    vectorCoords χ (hg.cov Y Z) =ᶠ[𝓝 (χ p)]
      vectorDeriv (christoffel (coefficients χ g)) (vectorCoords χ Y) (vectorCoords χ Z) := by
  have hm : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
    ⟨χ.map_source hp, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hp]⟩
  filter_upwards [(χ.isOpen_inter_preimage_symm ho).mem_nhds hm] with y hy
  obtain ⟨q, hq, rfl⟩ := χ.surjOn hy.1
  have hu' : q ∈ U := by
    have H : χ.symm (χ q) ∈ U := hy.2
    rwa [χ.left_inv hq] at H
  exact hg.cov_inChart hχ hq ((hZ.contMDiffAt (ho.mem_nhds hu')).mdifferentiableAt (by simp)) Y

theorem cov_cov_inChart (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (ho : IsOpen U) (hu : p ∈ U)
    (X : TangentField E M) (hY : SmoothOn Y U) (hZ : SmoothOn Z U) :
    vectorCoords χ (hg.cov X (hg.cov Y Z)) (χ p) =
      vectorDeriv (christoffel (coefficients χ g)) (vectorCoords χ X)
        (vectorDeriv (christoffel (coefficients χ g)) (vectorCoords χ Y) (vectorCoords χ Z)) (χ p) := by
  have h := ((hg.cov_smooth ho hY hZ).contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp)
  have he := hg.cov_coords_eventually hχ hp ho hu hZ Y
  rw [hg.cov_inChart hχ hp h, vectorDeriv, he.fderiv_eq (𝕜 := ℝ), he.eq_of_nhds]
  rfl

/-- The intrinsic commutator is tensorial and agrees with the previously constructed
mixed curvature operator. The fields are smooth only on `U`. -/
theorem mixed_eq_commutator (hg : SmoothMetric I g) (ho : IsOpen U)
    (hX : SmoothOn X U) (hY : SmoothOn Y U) (hZ : SmoothOn Z U) (hp : p ∈ U) :
    hg.mixed p (X p) (Y p) (Z p) =
      hg.cov X (hg.cov Y Z) p - hg.cov Y (hg.cov X Z) p -
        hg.cov (mlieBracket I X Y) Z p := by
  letI := FiniteDimensional.complete ℝ E
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hm := mem_chart_source E p
  have hΓ := (((hg.chart_metric hχ).smooth_christoffel.contDiffAt
    ((chartAt E p).open_target.mem_nhds ((chartAt E p).map_source hm))).differentiableAt (by simp))
  have hdX := (hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have hdY := (hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have hdZ := (hZ.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have h₂ : ContDiffAt ℝ 2 (vectorCoords (chartAt E p) Z) (chartAt E p p) :=
    ((vectorCoords_regularAt_iff hχ hm (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr
      (hZ.contMDiffAt (ho.mem_nhds hp))).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hB := chart_bracket hχ hm hdX hdY
  rw [← vectorCoords_apply hχ hm] at hB
  apply (differential hχ hm).injective
  rw [hg.mixed_inChart hχ hm, map_sub, map_sub, ← vectorCoords_apply hχ hm X,
    ← vectorCoords_apply hχ hm Y, ← vectorCoords_apply hχ hm Z,
    ← vectorCoords_apply hχ hm, ← vectorCoords_apply hχ hm, ← vectorCoords_apply hχ hm,
    hg.cov_cov_inChart hχ hm ho hp X hY hZ, hg.cov_cov_inChart hχ hm ho hp Y hX hZ,
    hg.cov_inChart hχ hm hdZ]
  have H := curvatureOp_eq_commutator hΓ (differentiableAt_vectorCoords hχ hm hdX)
    (differentiableAt_vectorCoords hχ hm hdY) h₂
  rw [H]
  congr 1
  unfold vectorDeriv
  rw [hB]
  rfl

end Curvature.SmoothMetric
