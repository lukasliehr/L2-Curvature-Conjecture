import Curvature.Hypersurface.Frames

/-!
# Contractions in arbitrary coordinates and the timelike projection

Definition 10.34 uses weighted component formulas in any chart. The
intrinsic trace definitions give these formulas on every basis, without
requiring an orthonormal chart. The timelike projection takes values
in the actual range of the differential of the embedding.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace Slice

variable (s : Slice E F) {x : E} {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ E)

omit [FiniteDimensional ℝ F] in
theorem mean_coordinates (hx : x ∈ s.U) :
    s.mean x = ∑ i, ∑ j, (gram (s.h x) e)⁻¹ i j * s.b x (e i) (e j) := by
  rw [mean, traceL_eq_sum _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [s.metric.coord_inverse_gram hx e, s.shape_lower hx]

omit [FiniteDimensional ℝ F] in
theorem normSq_coordinates (hx : x ∈ s.U) :
    s.normSq x = ∑ i, ∑ a, ∑ l, ∑ j, (gram (s.h x) e)⁻¹ i a *
      (gram (s.h x) e)⁻¹ j l * s.b x (e i) (e j) * s.b x (e a) (e l) := by
  rw [normSq, traceL_eq_sum _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [s.metric.coord_inverse_gram hx, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [s.shape_lower hx, s.b_symm hx, ← e.sum_repr (s.shape x (e i)), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, s.metric.coord_inverse_gram hx, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.shape_lower hx, s.metric.inverse_gram_symm hx e j l]
  ring

theorem divergence_coordinates (hx : x ∈ s.U) (v : E) :
    s.divergence x v = ∑ i, ∑ j, (gram (s.h x) e)⁻¹ i j * s.db x (e i) (e j) v := by
  rw [divergence, traceL_eq_sum _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [s.metric.coord_inverse_gram hx, ContinuousLinearMap.flip_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.shapeDerivative_lower hx, s.db_symm hx]

end Slice

namespace Embedded

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    {j : M → N} {g : BilinearField 𝓘(ℝ, F) N} {p : M}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ, F) (j p)} {ε : ℝ}
    (h : Embedded (E := E) g j T ε)

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

theorem mean_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ h.mean := by
  intro p
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  have he : h.mean =ᶠ[𝓝 p] (h.slice A).mean ∘ A.χ :=
    (A.χ.open_source.eventually_mem hp).mono fun _ hz => h.mean_inChart A hz
  have hc := (h.slice A).smooth_mean.contDiffAt (A.χ.open_target.mem_nhds (A.χ.map_source hp))
  exact (hc.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas A.hχ hp)).congr_of_eventuallyEq he

theorem normSq_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ h.normSq := by
  intro p
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  have he : h.normSq =ᶠ[𝓝 p] (h.slice A).normSq ∘ A.χ :=
    (A.χ.open_source.eventually_mem hp).mono fun _ hz => h.normSq_inChart A hz
  have hc := (h.slice A).smooth_normSq.contDiffAt (A.χ.open_target.mem_nhds (A.χ.map_source hp))
  exact (hc.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas A.hχ hp)).congr_of_eventuallyEq he

variable (ht : Embedded (E := E) g j T (-1))

include ht

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem projection_tangent (u : TangentSpace I p) :
    projection J g j T p (mfderiv I J j p u) = mfderiv I J j p u := by
  rw [projection, ht.ambient.symm, ht.normal, zero_smul, add_zero]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem projection_normal (p : M) : projection J g j T p (T p) = 0 := by
  rw [projection, ht.unit, neg_one_smul, add_neg_cancel]

theorem projection_mem (p : M) (V : TangentSpace J (j p)) :
    projection J g j T p V ∈ (mfderiv I J j p).range := by
  obtain ⟨A, hp⟩ := adapted_at ht.embedding p
  let L := differential A.hψ (A.maps hp)
  have he : L (projection J g j T p V) = (ht.slice A).project (A.χ p) (L V) := by
    rw [projection, map_add, map_smul]
    change _ = L V - ((-1 : ℝ) * coefficients A.ψ g (A.L (A.χ p)) (L V)
      (A.coords T (A.χ p))) • A.coords T (A.χ p)
    rw [← A.coord p hp, A.coords_apply hp, coefficients_apply A.hψ (A.maps hp)]
    simp [L]
  obtain ⟨u, hu⟩ := (ht.slice A).project_mem (A.χ.map_source hp) (L V)
  refine ⟨(differential A.hχ hp).symm u, L.injective ?_⟩
  rw [he]
  change differential A.hψ (A.maps hp) (mfderiv I J j p _) = _
  rw [A.differential_map ht.embedding hp, ContinuousLinearEquiv.apply_symm_apply]
  exact hu

end Embedded
end Curvature.Hypersurface
