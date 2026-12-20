import Curvature.Hypersurface.Second

/-!
# Signed curvature and trace identities on embedded hypersurfaces

The two adapted charts can be chosen independently at each point.
Orthonormal frames are only used to compare traces at that point.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {j : M → N} {g : BilinearField 𝓘(ℝ, F) N} {p : M}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ, F) (j p)} {ε : ℝ}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

theorem traces_inChart {G : BilinearField I M} (h : SmoothMetric I G)
    {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) :
    (∀ v w, h.ricciValue p v w = ricci (coefficients χ G) (χ p)
      (differential hχ hp v) (differential hχ hp w)) ∧
    h.scalar p = scalarCurvature (coefficients χ G) (χ p) := by
  obtain ⟨b, ε, hε, hb⟩ := h.exists_metric_frame p
  let c := b.map (differential hχ hp).toLinearEquiv
  have hc (i j) : coefficients χ G (χ p) (c i) (c j) = if i = j then ε i else 0 := by
    change coefficients χ G (χ p) (differential hχ hp (b i)) (differential hχ hp (b j)) = _
    rw [coefficients_apply hχ hp, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, hb]
  obtain ⟨hr, hs⟩ := h.signed_traces hε hb
  have he (v w) : h.ricciValue p v w = ricci (coefficients χ G) (χ p)
      (differential hχ hp v) (differential hχ hp w) := by
    rw [hr, (h.chart_metric hχ).ricci_signed (χ.map_source hp) hε hc]
    exact Finset.sum_congr rfl fun i _ => congrArg (ε i * ·) (h.four_inChart hχ hp _ _ _ _)
  refine ⟨he, ?_⟩
  rw [hs, (h.chart_metric hχ).scalar_signed (χ.map_source hp) hε hc]
  exact Finset.sum_congr rfl fun i _ => congrArg (ε i * ·) (he _ _)

namespace Embedded

variable (h : Embedded (E := E) g j T ε)

def mean (p : M) : ℝ := LinearMap.trace ℝ (TangentSpace I p) (h.shape p)

def normSq (p : M) : ℝ := LinearMap.trace ℝ (TangentSpace I p) ((h.shape p).comp (h.shape p))

def electric (p : M) (u v : TangentSpace I p) : ℝ :=
  h.ambient.four (j p) (T p) (mfderiv I J j p u) (T p) (mfderiv I J j p v)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem electric_symmetric (p : M) (u v : TangentSpace I p) :
    h.electric p u v = h.electric p v u := h.ambient.pair_symmetry _ _ _ _

theorem electric_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source)
    (u v : TangentSpace I p) :
    h.electric p u v = (h.slice A).electric (A.χ p) (differential A.hχ hp u)
      (differential A.hχ hp v) := by
  rw [electric, h.ambient.four_inChart A.hψ (A.maps hp), A.coord p hp,
    A.differential_map h.embedding hp, A.differential_map h.embedding hp,
    ← A.coords_apply hp T]
  rfl

theorem shape_conj (A : Adapted E F j) (hp : p ∈ A.χ.source) :
    (differential A.hχ hp).toLinearEquiv.conj (h.shape p) =
      ((h.slice A).shape (A.χ p)).toLinearMap := by
  apply LinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := (differential A.hχ hp).surjective u
  rw [LinearEquiv.conj_apply_apply]
  change differential A.hχ hp
    (h.shape p ((differential A.hχ hp).symm (differential A.hχ hp v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact h.shape_inChart A hp v

theorem mean_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source) :
    h.mean p = (h.slice A).mean (A.χ p) := by
  letI := tangent_finite I p
  rw [mean, ← LinearMap.trace_conj' _ (differential A.hχ hp).toLinearEquiv,
    h.shape_conj A hp, Slice.mean, traceL_apply]

theorem normSq_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source) :
    h.normSq p = (h.slice A).normSq (A.χ p) := by
  letI := tangent_finite I p
  have he : (differential A.hχ hp).toLinearEquiv.conj ((h.shape p).comp (h.shape p)) =
      (((h.slice A).shape (A.χ p)).comp ((h.slice A).shape (A.χ p))).toLinearMap := by
    apply LinearMap.ext
    intro u
    obtain ⟨v, rfl⟩ := (differential A.hχ hp).surjective u
    rw [LinearEquiv.conj_apply_apply]
    change differential A.hχ hp (h.shape p (h.shape p
      ((differential A.hχ hp).symm (differential A.hχ hp v)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, h.shape_inChart A hp, h.shape_inChart A hp]
    rfl
  rw [normSq, ← LinearMap.trace_conj' _ (differential A.hχ hp).toLinearEquiv,
    he, Slice.normSq, traceL_apply]

theorem tangent_ricci_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source)
    (v w : TangentSpace I p) :
    h.ambient.ricciValue (j p) (mfderiv I J j p v) (mfderiv I J j p w) =
      ricci (h.slice A).g ((h.slice A).L (A.χ p))
        (A.L (differential A.hχ hp v)) (A.L (differential A.hχ hp w)) := by
  rw [(traces_inChart h.ambient A.hψ (A.maps hp)).1, A.coord p hp,
    A.differential_map h.embedding hp, A.differential_map h.embedding hp]
  rfl

/-- Tangential curvature identity for either sign of the normal. -/
theorem gauss (p : M) (u v z w : TangentSpace I p) :
    h.ambient.four (j p) (mfderiv I J j p u) (mfderiv I J j p v)
      (mfderiv I J j p z) (mfderiv I J j p w) =
      h.induced.toSmoothMetric.four p u v z w -
        ε * (h.form p u z * h.form p v w - h.form p u w * h.form p v z) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [h.ambient.four_inChart A.hψ (A.maps hp), h.induced.toSmoothMetric.four_inChart A.hχ hp,
    A.coord p hp]
  simp only [A.differential_map h.embedding hp, h.form_inChart A hp]
  exact (h.slice A).gauss (A.χ.map_source hp) _ _ _ _

theorem ricci_formula (p : M) (v w : TangentSpace I p) :
    h.induced.toSmoothMetric.ricciValue p v w =
      h.ambient.ricciValue (j p) (mfderiv I J j p v) (mfderiv I J j p w) -
        ε * h.electric p v w + ε * (h.mean p * h.form p v w - h.form p v (h.shape p w)) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [(traces_inChart h.induced.toSmoothMetric A.hχ hp).1, h.tangent_ricci_inChart A hp,
    h.electric_inChart A hp, h.mean_inChart A hp, h.form_inChart A hp, h.form_inChart A hp,
    h.shape_inChart A hp]
  exact (h.slice A).signed_ricci (A.χ.map_source hp) _ _

theorem scalar_formula (p : M) :
    h.induced.toSmoothMetric.scalar p - ε * (h.mean p ^ 2 - h.normSq p) =
      h.ambient.scalar (j p) - 2 * ε * h.ambient.ricciValue (j p) (T p) (T p) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [(traces_inChart h.induced.toSmoothMetric A.hχ hp).2, h.mean_inChart A hp,
    h.normSq_inChart A hp, (traces_inChart h.ambient A.hψ (A.maps hp)).2,
    (traces_inChart h.ambient A.hψ (A.maps hp)).1, ← A.coords_apply hp T, A.coord p hp]
  exact (h.slice A).signed_scalar (A.χ.map_source hp)

end Embedded
end Curvature.Hypersurface
