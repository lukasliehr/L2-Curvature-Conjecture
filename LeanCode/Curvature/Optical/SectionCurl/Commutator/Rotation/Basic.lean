import Curvature.Optical.Transported.Metric

/-!
# The spatial metric, Codazzi contraction and rotation form

For `st:hodge:codazzi` a global spatial coordinate chart suffices.
No fixed ellipticity ratio or orientation is needed. The contraction
uses the actual section Levi-Civita connection at the given time.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open Sharp.Frame (Basis₂)
open ClosedData
open SectionCurl (spatial)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d univ x u) {t : ℝ}

local notation "R" => 𝓘(ℝ,X)

theorem cutMetric (ht : t ∈ Icc a c) :
    IsRiemannian R (fun y => P.γ (t,y)) := by
  have hm (y : X) : (t,y) ∈ P.domain := ⟨ClosedData.mem ht,mem_univ _⟩
  have hg : ContDiff ℝ ∞ (fun y => P.γ (t,y)) := by
    have hc : ContDiffOn ℝ ∞ P.γ (cylinder a c X) :=
      fun z hz => (P.smooth_γ ⟨hz,mem_univ _⟩).regular hz
    exact contDiffOn_univ.mp (hc.comp (f := fun y => (t,y))
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ClosedData.mem ht))
  refine ⟨smoothMetric_iff_entries.mpr
    ⟨fun y => P.γ_symm (hm y),fun y => (P.γ_invertible (hm y)).injective,?_⟩,
      fun y => P.γ_pos (hm y)⟩
  rw [Atlas.smoothEntries_iff_preferred]
  intro y
  refine hg.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt X y).open_target.mem_nhds ((chartAt X y).map_source
    (mem_chart_source X y))] with z hz
  rw [← chartMetric_eq_coefficients (E := X) (M := X) (fun x => P.γ (t,x)) y hz]
  have hi (p : X) : chartD R y p = ContinuousLinearMap.id ℝ X := by
    rw [chartD,extChartAt_model_space_eq_id]
    exact mfderiv_id
  ext v w
  rw [chartMetric_apply]
  simp only [hi]
  change P.γ (t,z) ((ContinuousLinearMap.id ℝ X).inverse v)
    ((ContinuousLinearMap.id ℝ X).inverse w) = _
  rw [ContinuousLinearMap.inverse_id]
  rfl

def Q (e : ℝ → X → Basis₂) (ht : t ∈ Icc a c) (y v : X) :=
  ∑ i, (bilinear (spatial (P.cutMetric ht) (fun q => P.K (t,q)) y (e t y i)) (e t y i) v -
    bilinear (spatial (P.cutMetric ht) (fun q => P.K (t,q)) y v) (e t y i) (e t y i))

def rotation (e : ℝ → X → Basis₂) (z : ℝ × X) (w : X) :=
  P.γ z (fderiv ℝ (fun q => e z.1 q 0) z.2 w +
    Chart.christoffel (fun q => P.γ (z.1,q)) z.2 w (e z.1 z.2 0)) (e z.1 z.2 1)

end Curvature.Optical.Transported
