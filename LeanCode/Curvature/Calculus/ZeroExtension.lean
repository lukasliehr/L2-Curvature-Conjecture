import Curvature.Geometry.Atlas

/-!
# Extension by zero from an open manifold subset

Compact support in the relative topology gives a closed support
inside the open set. Both the terminal and reference cutoffs in
Definition 32.5 and Green's tests in Definition 13.1 use this fact.

See `st:registration:reference-setting`, `st:green:conventions`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

theorem smooth_zero_extension {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {U : Set M} {ψ : M → ℝ} {k : ℕ∞ω}
    (ho : IsOpen U) (hψ : ContMDiffOn I 𝓘(ℝ,ℝ) k ψ U)
    (hk : HasCompactSupport (U.restrict ψ)) :
    ContMDiff I 𝓘(ℝ,ℝ) k (U.indicator ψ) ∧ HasCompactSupport (U.indicator ψ) ∧
      tsupport (U.indicator ψ) ⊆ U := by
  let K := Subtype.val '' tsupport (U.restrict ψ)
  have hc : IsCompact K := (show IsCompact (tsupport (U.restrict ψ)) from hk).image
    continuous_subtype_val
  have hs : tsupport (U.indicator ψ) ⊆ K := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    have hu : x ∈ U := by
      by_contra hn
      exact hx (indicator_of_notMem hn ψ)
    refine ⟨⟨x,hu⟩,subset_closure ?_,rfl⟩
    exact fun hz => hx ((indicator_of_mem hu ψ).trans hz)
  have hu : tsupport (U.indicator ψ) ⊆ U := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := hs hx
    exact y.property
  refine ⟨fun x => ?_,hc.of_isClosed_subset (isClosed_tsupport _) hs,hu⟩
  by_cases hx : x ∈ U
  · exact (hψ.contMDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq
      ((ho.eventually_mem hx).mono fun _ hz => indicator_of_mem hz ψ)
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hu h)))

end Curvature
