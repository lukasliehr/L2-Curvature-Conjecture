import Curvature.Harmonic.ChartInclusion

/-!
# Harmonic charts and radii on a connected component

Lemma 17.12, `st:x3-019:component`. The two directions match individual
charts on their full prescribed balls, including the Hessian bound and
the harmonic coordinate equations. No radius has to be attained.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Atlas
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Opens M)

variable [T2Space M] (p : M) {r ε : ℝ}
local notation "N" => componentDomain X p

theorem harmonic_pair {χ : OpenPartialHomeomorph N X} {ξ : OpenPartialHomeomorph M X}
    (h : ChartPair N χ ξ) (x : N) :
    IsHarmonicChart (restrict_riemannian hg N) x r ε χ ↔ IsHarmonicChart hg x.val r ε ξ := by
  have hn := h.hessian (g:=g)
  constructor
  · intro hc
    refine ⟨hc.positive,hc.tolerance,h.atlas,?_,(h.apply x).symm.trans hc.centered,?_,?_,
      hn.symm.trans_lt hc.finite,by rw [← hn]; exact hc.bound⟩
    · rw [← h.source,hc.source,component_ball hg p x]
    · intro i y hy
      rw [← h.source] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      rw [← h.coordinate hg hz]
      exact hc.harmonic _ _ hz
    · intro y hy v
      rw [← h.target] at hy
      rw [← h.forms (g:=g) hy]
      exact hc.comparison _ hy v
  · intro hc
    refine ⟨hc.positive,hc.tolerance,h.local_atlas,?_,(h.apply x).trans hc.centered,?_,?_,
      hn.trans_lt hc.finite,by rw [hn]; exact hc.bound⟩
    · apply Set.image_injective.mpr (Subtype.val_injective : Function.Injective (Subtype.val : N → M))
      rw [h.source,hc.source,component_ball hg p x]
    · intro i z hz
      rw [h.coordinate hg hz]
      exact hc.harmonic _ _ (h.mem hz)
    · intro y hy v
      rw [h.forms (g:=g) hy]
      exact hc.comparison y (h.target ▸ hy) v

theorem chart_to_ambient (x : N) {χ : OpenPartialHomeomorph N X}
    (hc : IsHarmonicChart (restrict_riemannian hg N) x r ε χ) :
    ∃ ξ, ChartPair N χ ξ ∧ IsHarmonicChart hg x.val r ε ξ := by
  obtain ⟨ξ,hh⟩ := chart_pair_ambient N hc.atlas x
  exact ⟨ξ,hh,(harmonic_pair hg p hh x).mp hc⟩

theorem chart_to_component (x : N) {ξ : OpenPartialHomeomorph M X}
    (hc : IsHarmonicChart hg x.val r ε ξ) :
    ∃ χ, ChartPair N χ ξ ∧ IsHarmonicChart (restrict_riemannian hg N) x r ε χ := by
  have hs : ξ.source ⊆ N := by
    rw [hc.source]
    exact (hg.spatialBall_subset_component _ _).trans
      ((component_clopen p).connectedComponent_subset x.property)
  obtain ⟨χ,hh⟩ := chart_pair_restrict N hc.atlas hs x
  exact ⟨χ,hh,(harmonic_pair hg p hh x).mpr hc⟩

theorem component_radius (x : N) (ε : ℝ) :
    radius (restrict_riemannian hg N) ε x = radius hg ε x.val := by
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun χ => iSup_le fun hc => ?_
    obtain ⟨ξ,-,hξ⟩ := chart_to_ambient hg p x hc
    exact radius_ge hg hξ
  · refine iSup_le fun r => iSup_le fun ξ => iSup_le fun hc => ?_
    obtain ⟨χ,-,hχ⟩ := chart_to_component hg p x hc
    exact radius_ge _ hχ

def component_ball_homeomorph (x : N) (r : ℝ) :
    (restrict_riemannian hg N).spatialBall x r ≃ₜ hg.spatialBall x.val r :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (component_ball hg p x r))

def component_closedBall_homeomorph (x : N) (r : ℝ) :
    closedBall (restrict_riemannian hg N) x r ≃ₜ closedBall hg x.val r :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (component_closedBall hg p x r))

theorem component_ball_coe (x : N) (r : ℝ)
    (z : (restrict_riemannian hg N).spatialBall x r) :
    (component_ball_homeomorph hg p x r z).val = z.val.val := rfl

theorem component_closedBall_coe (x : N) (r : ℝ)
    (z : closedBall (restrict_riemannian hg N) x r) :
    (component_closedBall_homeomorph hg p x r z).val = z.val.val := rfl

end Curvature.Harmonic
