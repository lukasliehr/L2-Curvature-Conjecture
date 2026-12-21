import Curvature.Graph.Tangency
import Curvature.Graph.ExactH.Direct
import Curvature.Geometry.AtlasConnection
import Curvature.Geometry.MetricDefinitions.Core

/-!
# Tangency of ordered maximal spacelike hypersurfaces

For `sc:graph:tangency`, compute mean curvature in the common
direct graph chart. At a point of contact the order already forces
equality of first derivatives, so no additional tangent plane
hypothesis is needed. The last statement returns equality of the
actual subsets on an open neighbourhood of the contact point.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph

open Sobolev (axis)

variable {G : MetricField} {O : Set Einstein.X} {Ω : Set X} {f g : X → ℝ}
    {M : Type*} [TopologicalSpace M] {p : M} {S₁ S₂ : Set M}
    {χ : OpenPartialHomeomorph M Einstein.X}

/-- The membership and range hypotheses used below follow directly
from equality of the chart image with the displayed graph. -/
theorem chart_graph_data {S : Set M}
    (hsub : ∀ y ∈ χ.target, Einstein.spacePart y ∈ Ω)
    (he : χ '' (S ∩ χ.source) = (fun x => Einstein.point (f x) x) '' Ω) :
    (∀ q ∈ χ.source, q ∈ S ↔ χ q 0 = f (Einstein.spacePart (χ q))) ∧
    ∀ x ∈ Ω, Einstein.point (f x) x ∈ χ.target := by
  constructor
  · intro q hq
    have hm := hsub (χ q) (χ.map_source hq)
    constructor
    · intro hs
      have hh := he ▸ (show χ q ∈ χ '' (S ∩ χ.source) from ⟨q,⟨hs,hq⟩,rfl⟩)
      obtain ⟨x,_,hx⟩ := hh
      rw [← hx,Einstein.point_time,Einstein.spacePart_point]
    · intro hf
      have hh : χ q ∈ χ '' (S ∩ χ.source) := by
        rw [he]
        exact ⟨_,hm,by dsimp only; rw [← hf,Einstein.point_spacePart]⟩
      obtain ⟨v,hv,hv'⟩ := hh
      exact χ.injOn hv.2 hq hv' ▸ hv.1
  · intro x hx
    have hh : Einstein.point (f x) x ∈ χ '' (S ∩ χ.source) := by
      rw [he]
      exact ⟨_,hx,rfl⟩
    obtain ⟨v,hv,hv'⟩ := hh
    exact hv' ▸ χ.map_source hv.2

theorem coincidence (hp : p ∈ χ.source) (h₀ : χ p = 0)
    (h₁ : ∀ q ∈ χ.source, q ∈ S₁ ↔ χ q 0 = f (Einstein.spacePart (χ q)))
    (h₂ : ∀ q ∈ χ.source, q ∈ S₂ ↔ χ q 0 = g (Einstein.spacePart (χ q)))
    (he : f =ᶠ[𝓝 (0:X)] g) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ χ.source ∧ S₁ ∩ W = S₂ ∩ W := by
  have hc : Continuous Einstein.spacePart := continuous_snd.comp Einstein.spacetime.symm.continuous
  have hy : ContinuousAt (Einstein.spacePart ∘ χ) p := hc.continuousAt.comp (χ.continuousAt hp)
  have h : (Einstein.spacePart ∘ χ) p = 0 := by rw [Function.comp_apply,h₀]; rfl
  have hh : ∀ᶠ q in 𝓝 p, q ∈ χ.source ∧
      f (Einstein.spacePart (χ q)) = g (Einstein.spacePart (χ q)) :=
    (χ.open_source.eventually_mem hp).and (hy.eventually (by rwa [h]))
  obtain ⟨W,hw,ho,hp'⟩ := mem_nhds_iff.mp hh
  refine ⟨W,ho,hp',fun q hq => (hw hq).1,?_⟩
  ext q
  exact and_congr_left fun hq => by
    rw [h₁ _ (hw hq).1,h₂ _ (hw hq).1,(hw hq).2]

theorem maximal_tangency (hG : Chart.IsMetricOn G O) (ho : IsOpen Ω) (hz : 0 ∈ Ω)
    (ht : ∀ y ∈ O, G y (axis 0) (axis 0) < 0)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (he : f 0 = g 0) (hn : ∀ x ∈ Ω, f x ≤ g x)
    (hm₁ : ∀ x ∈ Ω, Einstein.point (f x) x ∈ O)
    (hm₂ : ∀ x ∈ Ω, Einstein.point (g x) x ∈ O)
    (hp₁ : ∀ x ∈ Ω, (directH G x (f x) (fderiv ℝ f x)).PosDef)
    (hp₂ : ∀ x ∈ Ω, (directH G x (g x) (fderiv ℝ g x)).PosDef)
    (h₁ : ∀ x ∈ Ω, mean G Einstein.spacetime f x = 0)
    (h₂ : ∀ x ∈ Ω, mean G Einstein.spacetime g x = 0) :
    f =ᶠ[𝓝 (0:X)] g := by
  have hle : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  exact Tangency.graph hG ho hz hf hg he hn hm₂ hp₂
    (fun x hx => (direct_maximal_iff hG ho ht (hf.of_le hle) hm₁ hp₁ hx).mp (h₁ x hx))
    (fun x hx => (direct_maximal_iff hG ho ht (hg.of_le hle) hm₂ hp₂ hx).mp (h₂ x hx))

local notation "I" => 𝓘(ℝ,Einstein.X)

theorem maximal_tangency_in_chart [ChartedSpace Einstein.X M] [IsManifold I ∞ M]
    {γ : BilinearField I M} (hγ : IsLorentzian I γ)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (h₀ : χ p = 0)
    (hp₁ : p ∈ S₁) (hp₂ : p ∈ S₂)
    (hS₁ : ∀ q ∈ χ.source, q ∈ S₁ ↔ χ q 0 = f (Einstein.spacePart (χ q)))
    (hS₂ : ∀ q ∈ χ.source, q ∈ S₂ ↔ χ q 0 = g (Einstein.spacePart (χ q)))
    (ho : IsOpen Ω) (hz : 0 ∈ Ω)
    (ht : ∀ y ∈ χ.target, Atlas.coefficients χ γ y (axis 0) (axis 0) < 0)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hn : ∀ x ∈ Ω, f x ≤ g x)
    (hm₁ : ∀ x ∈ Ω, Einstein.point (f x) x ∈ χ.target)
    (hm₂ : ∀ x ∈ Ω, Einstein.point (g x) x ∈ χ.target)
    (hs₁ : ∀ x ∈ Ω, (directH (Atlas.coefficients χ γ) x (f x) (fderiv ℝ f x)).PosDef)
    (hs₂ : ∀ x ∈ Ω, (directH (Atlas.coefficients χ γ) x (g x) (fderiv ℝ g x)).PosDef)
    (h₁ : ∀ x ∈ Ω, mean (Atlas.coefficients χ γ) Einstein.spacetime f x = 0)
    (h₂ : ∀ x ∈ Ω, mean (Atlas.coefficients χ γ) Einstein.spacetime g x = 0) :
    f =ᶠ[𝓝 (0:X)] g ∧
      ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ χ.source ∧ S₁ ∩ W = S₂ ∩ W := by
  have he := ((hS₁ p hp).mp hp₁).symm.trans ((hS₂ p hp).mp hp₂)
  rw [h₀] at he
  have h := maximal_tangency (hγ.toSmoothMetric.chart_metric hχ) ho hz ht hf hg he hn
    hm₁ hm₂ hs₁ hs₂ h₁ h₂
  exact ⟨h,coincidence hp h₀ hS₁ hS₂ h⟩

end Curvature.Graph
