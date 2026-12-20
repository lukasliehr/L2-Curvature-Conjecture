import Curvature.Geometry.AlongMap.Charts

/-!
# The covariant derivative of a field along a C¹ map

The Christoffel contribution cancels the second derivative of the
transition applied to the parameter velocity and the given field.
This calculation proves the formula in every smooth chart.
-/

open Filter Set IsManifold Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.AlongMap

open Chart Atlas

variable {P E M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, P)

variable {H : P → M} {g : BilinearField 𝓘(ℝ,E) M} {V : Field E H}
    {χ ξ : OpenPartialHomeomorph M E} {x s t a : P} {O : Set P}

def D (_hg : SmoothMetric I g) (a : P) (V : Field E H) : Field E H := fun x =>
  let χ := chartAt E (H x)
  let hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) (H x)
  (differential hχ (mem_chart_source E (H x))).symm
    (coordinateD (christoffel (coefficients χ g)) (χ ∘ H) a (coords χ V) x)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem velocity_continuous (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O) (a : P) :
    ContinuousAlong O (velocity E H a) := by
  intro χ hχ x hx
  have hc := chart_c1 hχ hx.2 (hH.contMDiffAt (ho.mem_nhds hx.1))
  exact ((of_contDiffAt a hc).derivative.congr_of_eventuallyEq
    (coords_velocity_germ hχ hx.2 ho hx.1 hH a)).continuousWithinAt

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem velocity_regular (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hm : MixedMap E O s t H) : Regular O s (velocity E H t) := by
  intro χ hχ x hx hp
  exact (hm χ hχ x hx hp).left_right.congr (coords_velocity_germ hχ hp ho hx hH t)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem coords_change_part (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hx' : H x ∈ ξ.source) (hH : ContMDiffAt J I 1 H x)
    (hV : RegularAt a (coords χ V) x) :
    part a (coords ξ V) x =
      fderiv ℝ (fderiv ℝ (ξ ∘ χ.symm)) (χ (H x)) (part a (χ ∘ H) x) (coords χ V x) +
        fderiv ℝ (ξ ∘ χ.symm) (χ (H x)) (part a (coords χ V) x) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (ξ ∘ χ.symm)) (χ (H x)) :=
    (change_smooth hχ hξ hx hx').fderiv_right (by
      convert! ENat.natCast_le_of_coe_top_le_withTop le_rfl 2 using 1)
  have he := line_apply (line_comp (of_contDiffAt a (chart_c1 hχ hx hH)).has
    (hd.differentiableAt (by simp))) hV.has
  exact (he.congr_of_eventuallyEq
    (coords_change_germ hχ hξ hx hx' hH.continuousAt V)).lineDeriv

theorem coordinates_change (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hx' : H x ∈ ξ.source) (hH : ContMDiffAt J I 1 H x)
    (hV : RegularAt a (coords χ V) x) :
    fderiv ℝ (ξ ∘ χ.symm) (χ (H x))
      (coordinateD (christoffel (coefficients χ g)) (χ ∘ H) a (coords χ V) x) =
    coordinateD (christoffel (coefficients ξ g)) (ξ ∘ H) a (coords ξ V) x := by
  have hu : χ (H x) ∈ χ.target ∩ χ.symm ⁻¹' ξ.source :=
    ⟨χ.map_source hx,show χ.symm (χ (H x)) ∈ ξ.source by rwa [χ.left_inv hx]⟩
  have h := (hg.chart_pullback hχ hξ).christoffel_map hu
    (part a (χ ∘ H) x) (coords χ V x)
  have hh : fderiv ℝ (ξ ∘ χ.symm) (χ (H x)) (part a (χ ∘ H) x) = part a (ξ ∘ H) x := by
    rw [← coords_velocity hχ hx hH,← coords_velocity hξ hx' hH]
    exact coords_change hχ hξ hx hx' _
  rw [coords_change hχ hξ hx hx' V, hh, Function.comp_apply,χ.left_inv hx] at h
  rw [coordinateD,coordinateD, map_add, coords_change_part hχ hξ hx hx' hH hV]
  change _ + fderiv ℝ (ξ ∘ χ.symm) (χ (H x))
    (christoffel (coefficients χ g) (χ (H x)) (part a (χ ∘ H) x) (coords χ V x)) = _
  rw [h]
  simp only [Function.comp_apply]
  abel

theorem coords_D_at (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hx : H x ∈ χ.source) (hH : ContMDiffAt J I 1 H x)
    (hV : RegularAt a (coords χ V) x) :
    coords χ (D hg a V) x =
      coordinateD (christoffel (coefficients χ g)) (χ ∘ H) a (coords χ V) x := by
  have hξ := chart_mem_maximalAtlas («I» := I) (n := ∞) (H x)
  have hξx := mem_chart_source E (H x)
  have hv := change_regular hχ hξ hx hξx hH.continuousAt
    (of_contDiffAt a (chart_c1 hχ hx hH)) hV
  rw [← coordinates_change hg hξ hχ hξx hx hH hv, transition_apply hξ hξx hχ hx]
  rfl

theorem coords_D (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hV : Regular O a V) (hχ : χ ∈ maximalAtlas I ∞ M) (hx : x ∈ O) (hp : H x ∈ χ.source) :
    coords χ (D hg a V) =ᶠ[𝓝 x]
      coordinateD (christoffel (coefficients χ g)) (χ ∘ H) a (coords χ V) := by
  filter_upwards [ho.mem_nhds hx,(hH.contMDiffAt (ho.mem_nhds hx)).continuousAt.preimage_mem_nhds
    (χ.open_source.mem_nhds hp)] with y hy hy'
  exact coords_D_at hg hχ hy' (hH.contMDiffAt (ho.mem_nhds hy)) (hV χ hχ y hy hy')

theorem D_continuous (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hV : Regular O a V) : ContinuousAlong O (D hg a V) := by
  letI := FiniteDimensional.complete ℝ E
  intro χ hχ x hx
  have hc := (hg.chart_metric hχ).smooth_christoffel.continuousOn.continuousAt
    (χ.open_target.mem_nhds (χ.map_source hx.2))
  have hd := of_contDiffAt a (chart_c1 hχ hx.2 (hH.contMDiffAt (ho.mem_nhds hx.1)))
  exact ((coordinates_continuous (H := χ ∘ H) hc hd (hV χ hχ x hx.1 hx.2)).congr_of_eventuallyEq
    (coords_D hg ho hH hV hχ hx.1 hx.2)).continuousWithinAt

theorem D_regular (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O)
    (hm : MixedMap E O s t H) (hV : Mixed O s t V) : Regular O t (D hg s V) := by
  letI := FiniteDimensional.complete ℝ E
  intro χ hχ x hx hp
  have hd := (hg.chart_metric hχ).smooth_christoffel.contDiffAt
    (χ.open_target.mem_nhds (χ.map_source hp))
  exact (coordinates_regular (H := χ ∘ H) (hd.of_le (by simp)) (hm χ hχ x hx hp) (hV χ hχ x hx hp)).congr
    (coords_D hg ho hH hV.left hχ hx hp)

end Curvature.AlongMap
