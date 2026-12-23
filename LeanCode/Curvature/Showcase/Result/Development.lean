import Curvature.Showcase.Coordinates.Slice
import Curvature.Showcase.Ends.Flat
import Curvature.Showcase.Global.Limits
import Curvature.Showcase.Leaves.Regular
import Curvature.Showcase.Leaves.Size
import Curvature.Showcase.Result.Fields
import Curvature.Showcase.Spacetime.Vacuum

/-!
# From a smooth development to a development of the showcase

A smooth admissible normalized maximal development of the library over `[0,T]` gives a development
of the showcase with the same lapse, metrics and second forms in the labels. The vacuum equations,
the Cauchy property and the asymptotic flatness of the two notions are equivalent for fields that
represent the development. The other conditions hold for all such fields.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase

/-- A smooth development of the library over `[0,T]` matches a development of the showcase. -/
theorem exists_development {D : InitialData.{u}} {h : D.Good} {T : ℝ} (hT : 0 < T)
    (𝒟 : SmoothDevelopment.{u,v,w,z} (D.toMaximal h)) (hJ : 𝒟.J.carrier = Icc 0 T) :
    ∃ E : Development D T, Matches E 𝒟 := by
  have R := Result.represents 𝒟 hT hJ
  let n : ℝ → D.S → ℝ := Result.lapse 𝒟 hT hJ
  let γ : ℝ → Metric D.S := Result.metric 𝒟 hT hJ
  let κ : ℝ → Tensor2 D.S := Result.second 𝒟 hT hJ
  exact ⟨{
    n := n
    g := γ
    k := κ
    pos := hT
    smooth_n := fun x => R.smooth_lapse 𝒟.clock
      (IsManifold.chart_mem_maximalAtlas (M := (D.toMaximal h).M) x)
    smooth_g := fun x => R.smooth_metric 𝒟.clock
      (IsManifold.chart_mem_maximalAtlas (M := (D.toMaximal h).M) x)
    positive := fun s hs => R.positive hs
    second_form := fun s hs => R.evolution 𝒟.clock hs
    vacuum := (R.vacuum_iff 𝒟.clock hT).mp 𝒟.dev.vacuum
    maximal := fun s hs x => (trace_eq (γ s) (isRiemannian (γ s)) (κ s) x).trans
      (Result.trace_zero R hs (isRiemannian (γ s)) x)
    initial := ⟨metric_ext (Result.initial_metric R hT),Result.initial_second R hT⟩
    complete := fun s hs => (R.complete_iff ⟨s,hJ.ge hs⟩).mpr (𝒟.dev.complete _)
    cauchy := R.limits_of_cauchy 𝒟.dev.cauchy
    lapse := fun s hs => Result.lapse_tendsto R hs
    flat := (R.flat_iff hT).mpr 𝒟.admissible },R⟩

end Curvature.Showcase
