import Curvature.DivCurl.Notation.Geometry
import Curvature.Hypersurface.Definitions

/-!
# Maximal spacelike hypersurfaces in vacuum

Definition 135.6 (`st:weighted-divcurl:vacuum`). The normal takes values
in the ambient tangent fibres. The metric, connection, curvature and jets
there use the smooth extensions of the actual coordinate fields. Only
the original spacetime is required to satisfy the vacuum equation.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]

/-- A choice of the future timelike cone, described locally by reference
fields on an open cover. -/
structure TimeOrientation (J : ModelWithCorners ℝ F K) [IsManifold J ∞ N] (g : BilinearField J N) where
  future : ∀ q : N, TangentSpace J q → Prop
  local_reference : ∀ q : N, ∃ (U : Set N) (S : ∀ z, TangentSpace J z), IsOpen U ∧ q ∈ U ∧
    ContMDiffOn J J.tangent ∞ (fun z => Bundle.TotalSpace.mk' F z (S z)) U ∧
    ∀ z ∈ U, Timelike g (S z) ∧
      ∀ v, future z v ↔ Timelike g v ∧ g z v (S z) < 0

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]

local notation "I" => 𝓘(ℝ, E)

/-- Both dimensions, the local extension convention and the entire
pointwise vacuum requirement are recorded. The normal is smooth in
ambient tangent coordinates, including on a boundary hypersurface. -/
structure MaximalVacuum (g : BilinearField J N) (j : M → N)
    (T : ∀ p : M, TangentSpace J (j p)) (o : TimeOrientation J g) : Prop where
  spatial_dim : finrank ℝ E = 3
  ambient_dim : finrank ℝ F = 4
  atlas : HasChartExtensions J J (id : N → N)
  ambient : IsLorentzian J g
  vacuum : ambient.Vacuum
  embedding : Topology.IsEmbedding j
  smooth : ContMDiff I J ∞ j
  positive : ∀ p v, v ≠ 0 → 0 < inducedField I J j g p v v
  normal_smooth : ∀ a : N, ContMDiffOn I 𝓘(ℝ, F) ∞
    (fun p => chartD J a (j p) (T p)) (j ⁻¹' (extChartAt J a).source)
  unit : ∀ p, g (j p) (T p) (T p) = -1
  normal : ∀ p u, g (j p) (T p) (mfderiv I J j p u) = 0
  future : ∀ p, o.future (j p) (T p)
  maximal : ∀ p, ∀ b : Basis Spatial ℝ (TangentSpace I p),
    Observer.OrthoFrame (inducedField I J j g p).toBilinForm b →
      ∑ i, Hypersurface.secondForm I J ambient.toSmoothMetric j T p (b i) (b i) = 0

namespace MaximalVacuum

variable {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

/-- The actual second form, with the timelike normal sign. -/
def k : BilinearField I M := Hypersurface.secondForm I J h.ambient.toSmoothMetric j T

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem k_apply (p : M) (u v : TangentSpace I p) :
    h.k p u v = -g (j p) (Hypersurface.derivativeAlong I J h.ambient.toSmoothMetric j T p u)
      (mfderiv I J j p v) :=
  Hypersurface.secondForm_apply I J h.ambient.toSmoothMetric j T p u v

include h in
theorem spatial : IsRiemannian I (inducedField I J j g) := by
  refine ⟨smooth_inducedField h.ambient.toSmoothMetric (h.smooth.mdifferentiable (by simp))
    (chartExtensions_of_smooth h.smooth) ?_, h.positive⟩
  intro p v w he
  by_contra hvw
  have hp := h.positive p (v - w) (sub_ne_zero.mpr hvw)
  rw [map_sub (inducedField I J j g p), he, sub_self, zero_apply] at hp
  exact lt_irrefl _ hp

include h in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem immersion (p : M) : Function.Injective (mfderiv I J j p) := by
  intro u v he
  by_contra huv
  have hp := h.positive p (u - v) (sub_ne_zero.mpr huv)
  rw [inducedField_apply, map_sub, he, sub_self, map_zero] at hp
  exact lt_irrefl _ hp

theorem k_trace (p : M) (b : Frame h.spatial p) :
    ∑ i, h.k p (b.val i) (b.val i) = 0 := h.maximal p b.val b.property

include h in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem future_reference (p : M) (S : TangentSpace J (j p))
    (href : ∀ v, o.future (j p) v ↔ Timelike g v ∧ g (j p) v S < 0) :
    g (j p) (T p) S < 0 := ((href _).mp (h.future p)).2

end MaximalVacuum
end Curvature.DivCurl
