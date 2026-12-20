import Curvature.Hypersurface.SignedTraces

/-!
# The intrinsic derivative of the second form

Differentiate the rank-two field with the induced metric connection.
The pullback transformation law for covariant tensors shows that this
definition is independent of the chart. The insertion of the ambient
normal in the final curvature slot then gives the signed Codazzi equation.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem Slice.db_eq_covDeriv (s : Slice E F) {x : E} (hx : x ∈ s.U) (u v w : E) :
    s.db x u v w = covDeriv (christoffel s.h) ((covTwo (E := E)) ∘ s.b) x ![u, v, w] := by
  have hd := (s.smooth_b.contDiffAt (s.metric.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [covDeriv_apply, Fin.sum_univ_two, fderiv_comp _ (covTwo (E := E)).differentiableAt hd, (covTwo (E := E)).fderiv]
  rw [Slice.db, sub_sub]
  rfl

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    {j : M → N} {g : BilinearField 𝓘(ℝ, F) N} {p : M}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ, F) (j p)} {ε : ℝ}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

namespace Embedded

variable (h : Embedded (E := E) g j T ε)

theorem form_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    Tensor.RegularOn b ∞ (Tensor.ofFormField h.form) univ := by
  apply (Tensor.regularOn_ofFormField_iff b).mpr
  intro χ hχ
  exact (smooth_entries_iff b).mpr (h.form_smooth hχ)

/-- Intrinsic covariant derivative, with the differentiating direction first. -/
def derivative (p : M) (u v w : TangentSpace I p) : ℝ :=
  let χ := chartAt E p
  let L := differential (chart_mem_maximalAtlas («I» := I) (n := ∞) p) (mem_chart_source E p)
  covDeriv (christoffel (coefficients χ (inducedField I J j g)))
    ((covTwo (E := E)) ∘ coefficients χ h.form) (χ p) ![L u, L v, L w]

theorem derivative_chart {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (u v w : TangentSpace I p) :
    h.derivative p u v w =
      covDeriv (christoffel (coefficients χ (inducedField I J j g)))
        ((covTwo (E := E)) ∘ coefficients χ h.form) (χ p)
        ![differential hχ hp u, differential hχ hp v, differential hχ hp w] := by
  let ξ := chartAt E p
  have hξ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hξp := mem_chart_source E p
  let L := differential hξ hξp
  have hx : ξ p ∈ ξ.target ∩ ξ.symm ⁻¹' χ.source := by
    refine ⟨ξ.map_source hξp, ?_⟩
    change ξ.symm (ξ p) ∈ χ.source
    rwa [ξ.left_inv hξp]
  have ha := (covTwo (E := E)).contDiff.comp_contDiffOn (h.form_smooth hξ)
  have hb := (covTwo (E := E)).contDiff.comp_contDiffOn (h.form_smooth hχ)
  have he (y : E) (hy : y ∈ ξ.target ∩ ξ.symm ⁻¹' χ.source) (r : Fin 2 → E) :
      covTwo (E := E) (coefficients ξ h.form y) r =
      covTwo (E := E) (coefficients χ h.form ((χ ∘ ξ.symm) y)) (fun i => fderiv ℝ (χ ∘ ξ.symm) y (r i)) := by
    obtain ⟨q, hq, rfl⟩ := ξ.surjOn hy.1
    have hq' : q ∈ χ.source := by
      have hh : ξ.symm (ξ q) ∈ χ.source := hy.2
      rwa [ξ.left_inv hq] at hh
    rw [Function.comp_apply, ξ.left_inv hq]
    exact coefficients_transition hξ hq hχ hq' h.form _ _
  have H := (h.induced.toSmoothMetric.chart_pullback hξ hχ).covDeriv_map
    (ha.mono inter_subset_left) hb he hx ![L u, L v, L w]
  have hv : (fun i => fderiv ℝ (χ ∘ ξ.symm) (ξ p) (![L u, L v, L w] i)) =
      ![differential hχ hp u, differential hχ hp v, differential hχ hp w] := by
    funext i
    fin_cases i <;> simp [L, ξ, transition_apply hξ hξp hχ hp]
  change covDeriv _ _ (ξ p) _ = covDeriv _ _ ((χ ∘ ξ.symm) (ξ p)) _ at H
  rw [hv, Function.comp_apply, ξ.left_inv hξp] at H
  exact H

theorem derivative_inChart (A : Adapted E F j) (hp : p ∈ A.χ.source)
    (u v w : TangentSpace I p) :
    h.derivative p u v w = (h.slice A).db (A.χ p)
      (differential A.hχ hp u) (differential A.hχ hp v) (differential A.hχ hp w) := by
  have he : (covTwo (E := E)) ∘ coefficients A.χ h.form =ᶠ[𝓝 (A.χ p)] (covTwo (E := E)) ∘ (h.slice A).b := by
    filter_upwards [A.χ.open_target.mem_nhds (A.χ.map_source hp)] with x hx
    exact congrArg (covTwo (E := E)) (h.form_coefficients A hx)
  rw [h.derivative_chart A.hχ hp, (h.slice A).db_eq_covDeriv (A.χ.map_source hp),
    covDeriv_apply, covDeriv_apply, he.eq_of_nhds, he.fderiv_eq (𝕜 := ℝ)]
  rfl

theorem codazzi (p : M) (u v z : TangentSpace I p) :
    h.ambient.four (j p) (mfderiv I J j p u) (mfderiv I J j p v)
      (mfderiv I J j p z) (T p) =
      ε * (h.derivative p u v z - h.derivative p v u z) := by
  obtain ⟨A, hp⟩ := adapted_at h.embedding p
  rw [h.ambient.four_inChart A.hψ (A.maps hp), A.coord p hp, ← A.coords_apply hp T]
  simp only [A.differential_map h.embedding hp, h.derivative_inChart A hp]
  exact (h.slice A).codazzi (A.χ.map_source hp) _ _ _

end Embedded
end Curvature.Hypersurface
