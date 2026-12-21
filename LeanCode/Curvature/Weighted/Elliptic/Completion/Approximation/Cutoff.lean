import Curvature.Weighted.Elliptic.Geometry
import Curvature.Analysis.Partition

/-!
# A smooth cutoff around each partition support

For `st:weighted-elliptic-a:AE-complete`, a core has compact support
image. For an end, the complement of the chart image is compact.
Applying the same Euclidean cutoff theorem on the two sides gives
a multiplier with compactly supported derivative in both cases.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (classicalGradient Gradient HasWeakGradient)

structure ChartCutoff (F O : Set X) (b : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  range : ∀ x, b x ∈ Icc (0:ℝ) 1
  support : tsupport b ⊆ O
  plateau : ∀ x ∈ F, b =ᶠ[𝓝 x] fun _ => 1
  derivative : HasCompactSupport (fderiv ℝ b)

theorem chartCutoff_exists {F O : Set X} (hF : IsClosed F) (hO : IsOpen O) (hs : F ⊆ O)
    (hc : IsCompact F ∨ IsCompact Oᶜ) : ∃ b, ChartCutoff F O b := by
  rcases hc with h | h
  · obtain ⟨b,hb,hr,hk,ht,⟨U,hu,h₁,h₂⟩,_⟩ := euclidean_cutoff h hO hs
    exact ⟨b,hb,hr,ht,fun x hx =>
      eventually_of_mem (hu.mem_nhds (h₁ hx)) h₂,hk.fderiv ℝ⟩
  · obtain ⟨b,hb,hr,hk,ht,⟨U,hu,h₁,h₂⟩,_⟩ := euclidean_cutoff h hF.isOpen_compl (compl_subset_compl.mpr hs)
    refine ⟨fun x => 1 - b x,contDiff_const.sub hb,fun x =>
      ⟨sub_nonneg.mpr (hr x).2,sub_le_self _ (hr x).1⟩,?_,?_,?_⟩
    · have he : tsupport (fun x => 1 - b x) ⊆ Uᶜ := by
        apply closure_minimal _ hu.isClosed_compl
        exact fun x hx hx' => hx (sub_eq_zero.mpr (h₂ x hx').symm)
      exact he.trans (compl_subset_comm.mp h₁)
    · intro x hx
      have hh : x ∈ (tsupport b)ᶜ := fun h => ht h hx
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hh] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,sub_zero]
    · have he : fderiv ℝ (fun x => 1 - b x) = -fderiv ℝ b := by
        funext x
        exact (((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).sub
          ((hb.differentiable (by simp) x).hasFDerivAt)).fderiv).trans (zero_sub _)
      rw [he]
      exact (hk.fderiv ℝ).neg

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (A : CoreAtlas M) (i : A.Index)

theorem CoreAtlas.chart_cutoff :
    ∃ b, ChartCutoff (A.chart i '' tsupport (A.ζ i)) (A.chart i).target b := by
  refine chartCutoff_exists (A.closed_image i) (A.chart i).open_target (A.image_target i) ?_
  cases i with
  | inl e =>
    right
    have he : (A.chart (.inl e)).targetᶜ = closedBall (0:X) A.R₀ := by
      ext x
      change x ∉ (A.ends e).target ↔ _
      rw [A.end_mem,not_lt,mem_closedBall_zero_iff]
    rw [he]
    exact isCompact_closedBall _ _
  | inr j =>
    exact Or.inl ((A.core_compact j).image_of_continuousOn
      ((A.cores j).continuousOn.mono (A.support_source (.inr j))))

end Curvature.Weighted.Elliptic
