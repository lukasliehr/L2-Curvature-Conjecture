import Curvature.Geometry.AlongMap.Components

/-!
# Covariant derivatives along a C¹ map

Part 2, `st:geometry:along-map`. The real parameter space can be any
normed space, in particular Euclidean space of dimension zero or higher.
The hypotheses use only the indicated parameter directions. The mixed
identity has the manuscript's order `R(∂ₜ H, ∂ₛ H)V`.
-/

open Filter Set IsManifold Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.AlongMap

open Chart Atlas

variable {P E M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {H : P → M} {g : BilinearField 𝓘(ℝ,E) M} {x s t a : P} {O : Set P}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, P)

/-- On a restricted ambient field the operator agrees with the ambient
covariant derivative evaluated on the parameter velocity. -/
theorem D_pullback (hg : SmoothMetric I g) (hH : ContMDiffAt J I 1 H x)
    {Y : ∀ p : M, TangentSpace I p} (hY : ContMDiffAt I (I).tangent 1 (T% Y) (H x)) (a : P) :
    D hg a (fun y => Y (H y)) x = hg.vectorDerivative Y (H x) (velocity E H a x) := by
  let χ := chartAt E (H x)
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) (H x)
  have hp := mem_chart_source E (H x)
  have he : coords χ (H := H) (fun y => Y (H y)) =ᶠ[𝓝 x] vectorCoords χ Y ∘ (χ ∘ H) := by
    filter_upwards [hH.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hp)] with y hy
    exact (vectorCoords_apply hχ hy Y).symm
  have hc := of_contDiffAt a (chart_c1 hχ hp hH)
  have hd : ContDiffAt ℝ 1 (vectorCoords χ Y) (χ (H x)) :=
    (vectorCoords_regularAt_iff hχ hp (by
      convert! ENat.natCast_le_of_coe_top_le_withTop le_rfl 2 using 1 : (1:ℕ∞ω)+1 ≤ ∞)).mpr hY
  have hv := (hc.comp hd).congr he
  apply (differential hχ hp).injective
  change coords χ (D hg a (H := H) (fun y => Y (H y))) x = _
  rw [coords_D_at hg hχ hp hH hv, coordinateD, (part_germ a he).eq_of_nhds,
    (hc.part_comp hd).eq_of_nhds,hg.vectorDerivative_inChart hχ hp
      (hY.mdifferentiableAt (by simp)),← coords_velocity hχ hp hH]
  rfl

/-- All conclusions on the same open domain, with the mixed hypotheses
introduced only for the two mixed identities. -/
theorem along_map (hg : SmoothMetric I g) (ho : IsOpen O) (hH : ContMDiffOn J I 1 H O) :
    (∀ a (V : Field E H), Regular O a V → ContinuousAlong O (D hg a V)) ∧
    (∀ a (V W : Field E H), Regular O a V → Regular O a W → ∀ x ∈ O,
      HasLineDerivAt ℝ (fun y => g (H y) (V y) (W y))
        (g (H x) (D hg a V x) (W x) + g (H x) (V x) (D hg a W x)) x a) ∧
    (∀ s t, MixedMap E O s t H →
      (∀ x ∈ O, D hg s (velocity E H t) x = D hg t (velocity E H s) x) ∧
      ∀ V : Field E H, Mixed O s t V → ∀ x ∈ O,
        D hg t (D hg s V) x - D hg s (D hg t V) x =
          hg.mixed (H x) (velocity E H t x) (velocity E H s x) (V x)) :=
  ⟨fun _ _ hV => D_continuous hg ho hH hV,
    fun _ _ _ hV hW _ hx => metric_pairing hg ho hH hV hW hx,
    fun _ _ hm => ⟨fun _ hx => torsion hg ho hH hm hx,
      fun _ hV _ hx => curvature hg ho hH hm hV hx⟩⟩

end Curvature.AlongMap
