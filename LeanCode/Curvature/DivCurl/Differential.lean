import Curvature.Geometry.SpatialNorms
import Curvature.Geometry.Distance

/-!
# Pointwise lengths of scalar differentials

Definition 135.1, `st:weighted-divcurl:notation` (part20.tex, lines 2407–2419).
The operator norm on each tangent space is computed using the given metric.
-/

open Filter Metric Set Manifold Bundle
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

local notation "T" => (fun x : M => TangentSpace 𝓘(ℝ, E) x)

/-- Length of the differential of a scalar function. -/
def differentialNorm (χ : M → ℝ) (x : M) : ℝ :=
  letI : RiemannianBundle T := hg.tangentMetric
  ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ) χ x‖

theorem differentialNorm_nonneg (χ : M → ℝ) (x : M) : 0 ≤ hg.differentialNorm χ x := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact norm_nonneg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) χ x)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem sphere_ne_zero (v : sphere (0 : E) 1) : (v : E) ≠ 0 := by
  intro hv
  have hh := mem_sphere_zero_iff_norm.mp v.property
  simp [hv] at hh

/-- Compute the operator norm on a fixed model sphere, retaining the
actual norm of the tangent vector in the denominator. This also handles
an empty unit sphere in dimension zero. -/
private theorem opNorm_via_sphere {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : E ≃L[ℝ] F) (A : F →L[ℝ] G)
    (q : C(sphere (0 : E) 1, ℝ)) (hq : ∀ v, q v = ‖A (e v)‖ / ‖e v‖) :
    ‖A‖ = ‖q‖ := by
  have hpos (v : sphere (0 : E) 1) : 0 < ‖e v‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ e.injective).mpr (sphere_ne_zero v))
  have hnorm (v : sphere (0 : E) 1) : ‖q v‖ = ‖A (e v)‖ / ‖e v‖ := by
    rw [hq, Real.norm_of_nonneg (by positivity)]
  apply le_antisymm
  · refine A.opNorm_le_bound (norm_nonneg q) ?_
    intro x
    by_cases hx : x = 0
    · simp [hx]
    let w := e.symm x
    have hw : w ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hx
    let u : sphere (0 : E) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, hw])⟩
    have h := q.norm_coe_le_norm u
    rw [hnorm, div_le_iff₀ (hpos u)] at h
    change ‖A (e (‖w‖⁻¹ • w))‖ ≤ ‖q‖ * ‖e (‖w‖⁻¹ • w)‖ at h
    rw [map_smul, map_smul, norm_smul, norm_smul, mul_left_comm ‖q‖, show e w = x from
      e.apply_symm_apply x] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw)))
  · refine (q.norm_le (norm_nonneg A)).mpr fun v => ?_
    rw [hnorm, div_le_iff₀ (hpos v)]
    exact A.le_opNorm _

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuous_differentialNorm {χ : M → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 χ) :
    Continuous (hg.differentialNorm χ) := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI : IsContinuousRiemannianBundle E T :=
    ⟨hg.bundleMetric.inner, hg.bundleMetric.contMDiff.continuous, fun _ _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := trivializationAt E T x
  let S := sphere (0 : E) 1
  let L (y : e.baseSet) := (e.continuousLinearEquivAt ℝ y y.property).symm
  let v (p : e.baseSet × S) := L p.1 p.2
  have hv : Continuous (fun p : e.baseSet × S =>
      TotalSpace.mk' E (p.1 : M) (v p)) := by
    have h := e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (f := fun p : e.baseSet × S => ((p.1 : M), (p.2 : E)))
      (by fun_prop) (fun p => e.mem_target.mpr p.1.property)
    refine h.congr fun p => ?_
    exact e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) p.1 p.1.property p.2
  have hn : Continuous (fun p => ‖v p‖) := by
    simp_rw [norm_eq_sqrt_real_inner]
    exact (Continuous.inner_bundle (F := E) (E := T) (b := fun p : e.baseSet × S => (p.1 : M))
      (v := v) (w := v) hv hv).sqrt
  have hnum : Continuous (fun p : e.baseSet × S =>
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ) χ (p.1 : M) (v p)‖) := by
    simp_rw [norm_tangentSpace_vectorSpace]
    exact (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
      ((hχ.continuous_tangentMap le_rfl).comp hv))).norm
  let q : e.baseSet → S → ℝ := fun y u =>
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ) χ (y : M) (L y u)‖ / ‖L y u‖
  have hq : Continuous (Function.uncurry q) :=
    hnum.div hn fun p => norm_ne_zero_iff.mpr
      ((map_ne_zero_iff _ (L p.1).injective).mpr (sphere_ne_zero p.2))
  have he : ContinuousOn (hg.differentialNorm χ) e.baseSet := by
    rw [continuousOn_iff_continuous_restrict]
    refine (ContinuousMap.continuous_mkD_of_uncurry q 0 hq).norm.congr fun y => ?_
    have hqy : Continuous (q y) := hq.comp (Continuous.prodMk_right y)
    rw [ContinuousMap.mkD_of_continuous hqy]
    exact (opNorm_via_sphere (L y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) χ y) ⟨q y, hqy⟩
      (fun _ => rfl)).symm
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E T x
  exact (he x hx).continuousAt (e.open_baseSet.mem_nhds hx)

theorem differentialNorm_eq_zero {χ : M → ℝ} {x : M} (hx : x ∉ tsupport χ) :
    hg.differentialNorm χ x = 0 := by
  letI : RiemannianBundle T := hg.tangentMetric
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) χ x = 0 := by
    rw [he.mfderiv_eq]
    exact mfderiv_const
  unfold differentialNorm
  rw [hd]
  exact norm_zero (E := TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ) (χ x))

theorem differentialNorm_compactSupport {χ : M → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (hg.differentialNorm χ) := by
  apply IsCompact.of_isClosed_subset hχ (isClosed_tsupport _)
  exact closure_minimal (fun x hx => by_contra fun h => hx (hg.differentialNorm_eq_zero h))
    (isClosed_tsupport _)

end Curvature.IsRiemannian
