import Curvature.Showcase.Interface

/-!
# Metric, distance and completeness of the showcase

A smooth metric of mathlib is a Riemannian metric of the library with the same bilinear forms. The
distance of the showcase and the length distance of the library are the same `riemannianEDist`, so
the two notions of completeness only differ in the type of the tolerance. A two-tensor is smooth in
the maximal atlas if and only if its components are smooth in the preferred charts.
-/

open Set Filter MeasureTheory Manifold Bundle
open scoped ContDiff ENNReal Topology

noncomputable section

universe u

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]

/-- A metric is determined by its bilinear forms, since all other fields are properties. -/
theorem metric_ext {g g' : Metric S} (h : g.inner = g'.inner) : g = g' := by
  cases g
  cases g'
  cases h
  rfl

variable (g : Metric S)

theorem isRiemannian : IsRiemannian 𝓘₃ g.inner := isRiemannian_iff_bundle.mpr ⟨g, rfl⟩

variable (h : IsRiemannian 𝓘₃ g.inner) (k : Tensor2 S)

theorem dist_eq (x y : S) : dist g x y = h.edist x y := by
  have he : h.bundleMetric = g := metric_ext h.bundleMetric_inner
  unfold dist IsRiemannian.edist IsRiemannian.tangentMetric
  rw [he]

/-- The Cauchy condition with extended tolerances is the one with positive real tolerances. -/
theorem complete_iff : Complete g ↔ h.LengthComplete := by
  refine forall_congr' fun u => ?_
  simp only [dist_eq g h]
  refine imp_congr_left ⟨fun H ε hε => H _ (ENNReal.ofReal_pos.mpr hε), fun H ε hε => ?_⟩
  obtain ⟨r, _, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨N, hN⟩ := H r (ENNReal.ofReal_pos.mp hrε.1)
  exact ⟨N, fun i hi j hj => (hN i hi j hj).trans hrε.2⟩

omit [IsManifold 𝓘₃ ∞ S] in
/-- The components of the showcase are the coefficients of the library on the standard basis. -/
theorem comp_apply (φ : OpenPartialHomeomorph S E3) (y : E3) (i j : Fin 3) :
    comp φ k y i j = Atlas.coefficients φ k y (Initial.basis i) (Initial.basis j) := by
  simp only [Initial.basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

theorem smoothEntries_iff : Atlas.SmoothEntries Initial.basis k ↔
    ∀ x i j, ContDiffOn ℝ ∞ (fun y => comp (chartAt E3 x) k y i j) (chartAt E3 x).target := by
  simp only [comp_apply]
  refine ⟨fun H x => H _ (IsManifold.chart_mem_maximalAtlas x), fun H => ?_⟩
  refine (Atlas.smoothEntries_iff_preferred _).mpr fun p => ?_
  exact ((Atlas.smooth_entries_iff _).mp (H p)).contDiffAt
    ((chartAt E3 p).open_target.mem_nhds ((chartAt E3 p).map_source (mem_chart_source E3 p)))

end Curvature.Showcase
