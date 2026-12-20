import Curvature.Hypersurface.Definitions
import Curvature.Hypersurface.Basic
import Curvature.Geometry.GeometricCurvature

/-!
# Adapted charts for an embedded hypersurface

The existence of a pair of adapted maximal-atlas charts follows from
the smooth embedding. Its derivative in these charts is the inclusion
of a linear subspace. The smooth positive metric on the source is
obtained by pulling back the ambient metric.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] {j : M → N}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable (E F) in
structure Adapted (j : M → N) where
  χ : OpenPartialHomeomorph M E
  ψ : OpenPartialHomeomorph N F
  hχ : χ ∈ maximalAtlas I ∞ M
  hψ : ψ ∈ maximalAtlas J ∞ N
  L : Lin E F
  injective : Function.Injective L
  maps : MapsTo j χ.source ψ.source
  coord : ∀ p ∈ χ.source, ψ (j p) = L (χ p)

theorem adapted_at (hj : IsSmoothEmbedding I J ∞ j) (p : M) :
    ∃ A : Adapted E F j, p ∈ A.χ.source := by
  obtain ⟨K, h₁, h₂, h⟩ := hj.isImmersion.isImmersionAt p
  let L : Lin E F := h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E K)
  have hi : Function.Injective L :=
    fun _ _ he => congrArg Prod.fst (h.equiv.injective he)
  have hc (z) (hz : z ∈ h.domChart.source) : h.codChart (j z) = L (h.domChart z) := by
    have hs : z ∈ (h.domChart.extend I).source := by rwa [OpenPartialHomeomorph.extend_source]
    have he := h.writtenInCharts ((h.domChart.extend I).map_source hs)
    change h.codChart (j (h.domChart.symm (h.domChart z))) = h.equiv (h.domChart z, 0) at he
    rwa [h.domChart.left_inv hz] at he
  exact ⟨⟨h.domChart, h.codChart, h.domChart_mem_maximalAtlas, h.codChart_mem_maximalAtlas,
    L, hi, h.mapsto_domChart_source_codChart_source, hc⟩, h.mem_domChart_source⟩

namespace Adapted

variable (A : Adapted E F j) {p : M}

def coords (Y : ∀ r : M, TangentSpace J (j r)) (x : E) : F :=
  mfderiv J J A.ψ (j (A.χ.symm x)) (Y (A.χ.symm x))

theorem coords_apply (hp : p ∈ A.χ.source) (Y : ∀ r : M, TangentSpace J (j r)) :
    A.coords Y (A.χ p) = differential A.hψ (A.maps hp) (Y p) := by
  unfold coords
  rw [A.χ.left_inv hp]
  rfl

theorem maps_target : MapsTo A.L A.χ.target A.ψ.target := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := A.χ.surjOn hx
  rw [← A.coord p hp]
  exact A.ψ.map_source (A.maps hp)

theorem differential_map (hj : IsSmoothEmbedding I J ∞ j) (hp : p ∈ A.χ.source)
    (u : TangentSpace I p) :
    differential A.hψ (A.maps hp) (mfderiv I J j p u) = A.L (differential A.hχ hp u) := by
  have he : A.ψ ∘ j ∘ A.χ.symm =ᶠ[𝓝 (A.χ p)] A.L := by
    filter_upwards [A.χ.open_target.mem_nhds (A.χ.map_source hp)] with x hx
    obtain ⟨q, hq, rfl⟩ := A.χ.surjOn hx
    rw [Function.comp_apply, Function.comp_apply, A.χ.left_inv hq, A.coord q hq]
  have h := coordinate_deriv A.hχ hp A.hψ (A.maps hp)
    (hj.contMDiff.mdifferentiable (by simp) p) (differential A.hχ hp u)
  rw [he.fderiv_eq (𝕜 := ℝ), A.L.fderiv, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

end Adapted

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] {g : BilinearField 𝓘(ℝ, F) N}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ, F) (j p)} {ε : ℝ}

/-- The hypotheses on an embedded hypersurface and an arbitrary signed
unit normal. Smoothness of the section is expressed in the adapted charts. -/
structure Embedded (g : BilinearField J N) (j : M → N) (T : ∀ p : M, TangentSpace J (j p))
    (ε : ℝ) : Prop where
  ambient : SmoothMetric J g
  embedding : IsSmoothEmbedding I J ∞ j
  codim : finrank ℝ F = finrank ℝ E + 1
  sign : ε * ε = 1
  positive : ∀ p u, u ≠ 0 → 0 < inducedField I J j g p u u
  smooth : ∀ A : Adapted E F j, ContDiffOn ℝ ∞ (A.coords T) A.χ.target
  unit : ∀ p, g (j p) (T p) (T p) = ε
  normal : ∀ p u, g (j p) (T p) (mfderiv I J j p u) = 0

namespace Embedded

variable (h : Embedded (E := E) g j T ε)

include h in
theorem induced : IsRiemannian I (inducedField I J j g) := by
  refine ⟨smooth_embedded_metric h.ambient h.embedding ?_, h.positive⟩
  intro p v w he
  by_contra hvw
  have hp := h.positive p (v - w) (sub_ne_zero.mpr hvw)
  rw [map_sub (inducedField I J j g p), he, sub_self, zero_apply] at hp
  exact lt_irrefl _ hp

/-- The adapted chart data use exactly the two metrics and the given normal. -/
def slice (A : Adapted E F j) : Slice E F where
  U := A.χ.target
  V := A.ψ.target
  L := A.L
  g := coefficients A.ψ g
  h := coefficients A.χ (inducedField I J j g)
  N := A.coords T
  ε := ε
  sign := h.sign
  codim := h.codim
  ambient := h.ambient.chart_metric A.hψ
  metric := h.induced.toSmoothMetric.chart_metric A.hχ
  maps := A.maps_target
  injective := A.injective
  positive := by
    intro x hx u hu
    obtain ⟨p, hp, rfl⟩ := A.χ.surjOn hx
    rw [coefficients_apply A.hχ hp]
    exact h.positive p _ ((map_ne_zero_iff _ (differential A.hχ hp).symm.injective).mpr hu)
  smooth := h.smooth A
  unit := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := A.χ.surjOn hx
    rw [← A.coord p hp, A.coords_apply hp, coefficients_apply A.hψ (A.maps hp),
      ContinuousLinearEquiv.symm_apply_apply, h.unit]
  normal := by
    intro x hx u
    obtain ⟨p, hp, rfl⟩ := A.χ.surjOn hx
    obtain ⟨v, rfl⟩ := (differential A.hχ hp).surjective u
    rw [← A.coord p hp, A.coords_apply hp, ← A.differential_map h.embedding hp v,
      coefficients_apply A.hψ (A.maps hp), ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, h.normal]
  induced := by
    intro x hx u v
    obtain ⟨p, hp, rfl⟩ := A.χ.surjOn hx
    obtain ⟨a, rfl⟩ := (differential A.hχ hp).surjective u
    obtain ⟨b, rfl⟩ := (differential A.hχ hp).surjective v
    rw [← A.coord p hp, ← A.differential_map h.embedding hp a,
      ← A.differential_map h.embedding hp b, coefficients_apply A.hψ (A.maps hp),
      coefficients_apply A.hχ hp]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rfl

end Embedded
end Curvature.Hypersurface
