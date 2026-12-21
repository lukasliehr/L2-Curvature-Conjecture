import Curvature.Terminal.Slots.Boundary.Second
import Curvature.DivCurl.Extension.Collar

/-!
# Straightening an arbitrary spacelike embedding at a face

Use the original smooth metric representative at the base point.
Its signature persists on a small open neighborhood. The coordinate
map with the chosen normal as its last column is invertible there.
No extension of the vacuum equation is used.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots
open Harmonic (X)
open DivCurl
open DivCurl.MaximalVacuum (position normalCoord patch normalD position_apply
  normalCoord_apply mem_patch correction)
open Chart Atlas Hypersurface
open Tensor.WeightedContractions

local notation "I" => 𝓘(ℝ,X)
variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

namespace Plaque

variable {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    (h : Plaque g j T) {p q : M}

include h in
omit [IsManifold I ∞ M] in
theorem lorentzian_extension (p : M) :
    ∃ (V : Set F) (G : F → Form F), MetricRepresentative J g (j p) (j p) G V ∧
      ∀ y ∈ V, ∃ B : Basis Slot ℝ F, Observer.LorentzFrame (G y).toBilinForm B 0 := by
  let a := j p
  have ha := mem_extChartAt_source («I» := J) a
  obtain ⟨W, H, A, hc⟩ := exists_metricRepresentative J ha h.ambient.symm
    (h.ambient.nondegenerate a) (h.ambient.entries a a ha)
  refine ⟨W, H, A, fun y hy => ?_⟩
  obtain ⟨P, hP⟩ := hc y hy
  obtain ⟨D, hD⟩ := chartD_invertible J ha
  obtain ⟨b, hb⟩ := h.ambient.frame a
  let e := finCongr h.ambient_dim
  let B := b.reindex e
  have hB : Observer.LorentzFrame (g a).toBilinForm B 0 := by
    intro i k
    have he : e ⟨0, by have := h.ambient_dim; omega⟩ = (0 : Slot) := rfl
    unfold B
    rw [Basis.reindex_apply, Basis.reindex_apply, hb]
    simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq, he]
  let L := D.toLinearEquiv.trans P.symm
  have ht (i : Slot) : P (L (B i)) = chartD J a a (B i) :=
    (P.apply_symm_apply _).trans (DFunLike.congr_fun hD (B i))
  refine ⟨B.map L, fun i k => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply, Basis.map_apply, Basis.map_apply, hP, ht, ht,
    chartMetric_map J g ha]
  exact hB i k

def collarMap (_h : Plaque g j T) (p : M) : X × ℝ → F :=
  Collar.map (position J j (chartAt X p) (j p)) (normalCoord J T (chartAt X p) (j p))

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
omit [IsManifold J ∞ N] in
theorem collar_position (hq : q ∈ (chartAt X p).source) :
    h.collarMap p (chartAt X p q, 0) = extChartAt J (j p) (j q) := by
  rw [collarMap, Collar.map_zero, position_apply hq]

theorem collar_deriv (hq : q ∈ (chartAt X p).source)
    (hj : j q ∈ (extChartAt J (j p)).source) (u : TangentSpace I q) (t : ℝ) :
    fderiv ℝ (h.collarMap p) (chartAt X p q, 0)
      (differential (chart_mem_maximalAtlas («I» := I) p) hq u, t) =
      chartD J (j p) (j q) (mfderiv I J j q u + t • T q) := by
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have ho := (h.patch_open (chartAt X p) (j p)).mem_nhds (mem_patch hq hj)
  have hf := ((h.position_smooth hc _).contDiffAt ho).differentiableAt (by simp)
  have hn := ((h.normalCoord_smooth hc _).contDiffAt ho).differentiableAt (by simp)
  rw [collarMap, Collar.deriv_zero hf hn, h.position_deriv hc hq hj, normalCoord_apply hq,
    map_add, map_smul]

theorem collar_injective (p : M) :
    Function.Injective (fderiv ℝ (h.collarMap p) (chartAt X p p, 0)) := by
  have hp := mem_chart_source X p
  have hj := mem_extChartAt_source («I» := J) (j p)
  let e := differential (chart_mem_maximalAtlas («I» := I) p) hp
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (h.collarMap p) _).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x, t⟩ hx
  obtain ⟨u, rfl⟩ := e.surjective x
  change fderiv ℝ (h.collarMap p) (chartAt X p p, 0) (e u, t) = 0 at hx
  have he := (chartD_invertible J hj).injective
    ((h.collar_deriv hp hj u t).symm.trans (hx.trans (map_zero _).symm))
  have hz := congrArg (g (j p) (T p)) he
  rw [map_add, map_smul, h.normal, h.unit, map_zero, smul_eq_mul] at hz
  have ht : t = 0 := by linarith
  rw [ht, zero_smul, add_zero] at he
  have hu := h.immersion p (he.trans (map_zero _).symm)
  simp [ht, hu]

/-- Data of a single compatible open extension and its straightening. -/
structure Extension (p : M) where
  domain : Set F
  metric : F → Form F
  rep : MetricRepresentative J g (j p) (j p) metric domain
  signature : ∀ y ∈ domain, ∃ B : Basis Slot ℝ F,
    Observer.LorentzFrame (metric y).toBilinForm B 0
  chart : OpenPartialHomeomorph (X × ℝ) F
  chart_eq : ⇑chart = h.collarMap p
  center : (chartAt X p p, 0) ∈ chart.source
  subset : chart.source ⊆ Prod.fst ⁻¹' patch J j (chartAt X p) (j p)
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target
  pull : MetricPullbackOn (h.collarMap p) (Collar.pulled (h.collarMap p) metric) metric
    chart.source chart.source domain

theorem local_extension (p : M) : Nonempty (h.Extension p) := by
  obtain ⟨V, G, A, hs⟩ := h.lorentzian_extension p
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have ho := (h.patch_open (chartAt X p) (j p)).preimage
    (continuous_fst (Y := ℝ))
  have hdim : finrank ℝ (X × ℝ) = finrank ℝ F := by
    rw [Module.finrank_prod, h.spatial_dim, h.ambient_dim, Module.finrank_self]
  have hm : h.collarMap p (chartAt X p p, 0) ∈ V := by
    rw [h.collar_position (mem_chart_source X p)]
    exact A.mem
  obtain ⟨e, he, hx, hu, hi, hP⟩ := Collar.local_pullback hdim A.metric ho
    (Collar.smooth (h.position_smooth hc (j p)) (h.normalCoord_smooth hc (j p)))
    (mem_patch (mem_chart_source X p) A.source) hm (h.collar_injective p)
  exact ⟨⟨V, G, A, hs, e, he, hx, hu, hi, hP⟩⟩

end Plaque
end Curvature.Terminal.Slots
