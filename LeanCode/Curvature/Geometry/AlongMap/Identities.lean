import Curvature.Geometry.AlongMap.Derivative
import Curvature.Geometry.GeometricCurvature

/-! # Metric, torsion and curvature identities for fields along a map -/

open Filter Set IsManifold Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.AlongMap

open Chart Atlas

variable {P E M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {H : P → M} {g : BilinearField 𝓘(ℝ,E) M} {V W : Field E H}
    {χ : OpenPartialHomeomorph M E} {x s t a : P} {O : Set P}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, P)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem pairing_coords (g : BilinearField I M) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (V W : Field E H) :
    g (H x) (V x) (W x) = coefficients χ g (χ (H x)) (coords χ V x) (coords χ W x) := by
  rw [coords_eq hχ hx,coords_eq hχ hx,coefficients_apply hχ hx,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem metric_pairing (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hV : Regular O a V) (hW : Regular O a W) (hx : x ∈ O) :
    HasLineDerivAt ℝ (fun y => g (H y) (V y) (W y))
      (g (H x) (D hg a V x) (W x) + g (H x) (V x) (D hg a W x)) x a := by
  let χ := chartAt E (H x)
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) (H x)
  have hp := mem_chart_source E (H x)
  have hd := hH.contMDiffAt (ho.mem_nhds hx)
  have hv := hV χ hχ x hx hp
  have hw := hW χ hχ x hx hp
  rw [pairing_coords g hχ hp (D hg a V),pairing_coords g hχ hp V (D hg a W),
    coords_D_at hg hχ hp hd hv,coords_D_at hg hχ hp hd hw]
  refine (coordinates_compatible (H := χ ∘ H) (hg.chart_metric hχ) (χ.map_source hp)
    (of_contDiffAt a (chart_c1 hχ hp hd)) hv hw).congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hp)] with y hy
  exact pairing_coords g hχ hy V W

theorem D_velocity (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hm : MixedMap E O s t H) (hχ : χ ∈ maximalAtlas I ∞ M) (hx : x ∈ O)
    (hp : H x ∈ χ.source) :
    differential hχ hp (D hg s (velocity E H t) x) =
      coordinateD (christoffel (coefficients χ g)) (χ ∘ H) s (part t (χ ∘ H)) x := by
  have he := coords_velocity_germ hχ hp ho hx hH t
  rw [← coords_eq hχ hp,(coords_D hg ho hH (velocity_regular ho hH hm) hχ hx hp).eq_of_nhds,
    coordinateD,coordinateD,he.eq_of_nhds,(part_germ s he).eq_of_nhds]

theorem torsion (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hm : MixedMap E O s t H) (hx : x ∈ O) :
    D hg s (velocity E H t) x = D hg t (velocity E H s) x := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) (H x)
  have hp := mem_chart_source E (H x)
  apply (differential hχ hp).injective
  rw [D_velocity hg ho hH hm hχ hx hp,D_velocity hg ho hH hm.symm hχ hx hp]
  exact coordinates_torsion (H := chartAt E (H x) ∘ H)
    (hg.chart_metric hχ) ((chartAt E (H x)).map_source hp) (hm _ hχ _ hx hp)

theorem D_twice (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hm : MixedMap E O s t H) (hV : Mixed O s t V)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hx : x ∈ O) (hp : H x ∈ χ.source) :
    let Γ := christoffel (coefficients χ g)
    differential hχ hp (D hg t (D hg s V) x) =
      coordinateD Γ (χ ∘ H) t (coordinateD Γ (χ ∘ H) s (coords χ V)) x := by
  have he := coords_D hg ho hH hV.left hχ hx hp
  dsimp only
  rw [← coords_eq hχ hp,(coords_D hg ho hH (D_regular hg ho hH hm hV) hχ hx hp).eq_of_nhds,
    coordinateD,coordinateD,he.eq_of_nhds,(part_germ t he).eq_of_nhds]

theorem curvature (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hm : MixedMap E O s t H) (hV : Mixed O s t V) (hx : x ∈ O) :
    D hg t (D hg s V) x - D hg s (D hg t V) x =
      hg.mixed (H x) (velocity E H t x) (velocity E H s x) (V x) := by
  letI := FiniteDimensional.complete ℝ E
  let χ := chartAt E (H x)
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) (H x)
  have hp := mem_chart_source E (H x)
  have hd := hH.contMDiffAt (ho.mem_nhds hx)
  have hΓ := ((hg.chart_metric hχ).smooth_christoffel.contDiffAt
    (χ.open_target.mem_nhds (χ.map_source hp))).differentiableAt (by simp)
  apply (differential hχ hp).injective
  rw [map_sub,D_twice hg ho hH hm hV hχ hx hp,D_twice hg ho hH hm.symm hV.symm hχ hx hp,
    hg.mixed_inChart hχ hp, ← coords_eq hχ hp,← coords_eq hχ hp,← coords_eq hχ hp,
    coords_velocity hχ hp hd,coords_velocity hχ hp hd]
  exact coordinates_curvature (H := χ ∘ H) hΓ (hm _ hχ _ hx hp) (hV _ hχ _ hx hp)

end Curvature.AlongMap
