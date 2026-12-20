import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Lifting a loop contained in a single Euclidean chart

Part 12, Lemma 84.2 (`st:fm119-1:sphere-inverse`). Contract the loop in
the chart. Its two endpoint curves in the homotopy agree, so their lifts
agree once one knows that the final lifted path is constant.
-/

open Set
open scoped unitInterval

namespace Curvature.Angular

/-- A lift of a loop in a full Euclidean chart has equal endpoints. -/
theorem lift_chart_loop {M N H : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : M → N} (cov : IsCoveringMap f)
    (c : C(I, M)) (e : OpenPartialHomeomorph N H) (he : e.target = univ)
    (hs : ∀ t, f (c t) ∈ e.source) (hloop : f (c 0) = f (c 1)) :
    c 0 = c 1 := by
  let β := fun t ↦ e (f (c t))
  have hβ : Continuous β :=
    e.continuousOn.comp_continuous (cov.continuous.comp c.continuous) hs
  have he' : Continuous e.symm :=
    continuousOn_univ.mp (he ▸ e.continuousOn_symm : ContinuousOn e.symm univ)
  let H₀ : C(I × I, N) :=
    ⟨fun z ↦ e.symm ((1 - (z.1 : ℝ)) • β z.2), by fun_prop⟩
  have h₀ (t : I) : H₀ (0, t) = f (c t) := by
    change e.symm ((1 - ((0 : I) : ℝ)) • β t) = _
    simp [β, e.left_inv (hs t)]
  let L := cov.liftHomotopy H₀ c h₀
  have hL (s t : I) : f (L (s,t)) = e.symm ((1 - (s : ℝ)) • β t) :=
    congrFun (cov.liftHomotopy_lifts H₀ c h₀) (s, t)
  have hc : L (1,0) = L (1,1) := by
    refine cov.const_of_comp (g := fun t ↦ L (1,t)) (by fun_prop) ?_ 0 1
    intro t t'
    simp [hL]
  have hsame : (fun s ↦ L (s,0)) = (fun s ↦ L (s,1)) := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 1 hc
    funext s
    simp only [Function.comp_apply, hL, β, hloop]
  exact (cov.liftHomotopy_zero H₀ c h₀ 0).symm.trans
    ((congrFun hsame 0).trans (cov.liftHomotopy_zero H₀ c h₀ 1))

end Curvature.Angular
