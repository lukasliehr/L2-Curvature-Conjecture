import Curvature.Graph.Labels.Basic
import Curvature.Graph.ExactH.Basic
import Curvature.Weighted.Elliptic.Geometry

/-!
# A compact coordinate ball in a working label chart

Lemma 28.24 (`st:fd030-3:heights`). The closed ball is still
inside the working domain. Classes are measured on the open ball,
and continuous coefficient fields are evaluated on its closure.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights
open WaveAtlas (Layout Selection CollarParameters)
open Weighted (Region vol)
open Labels (Index label working)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}

structure Ball (S : Selection p E) (i : Index S) where
  x₀ : X
  r : ℝ
  pos : 0 < r
  inside : Metric.closedBall x₀ r ⊆ (working S i : Set X)

namespace Ball

variable (P : Ball S i)

def O : Region := ⟨Metric.ball P.x₀ P.r,Metric.isOpen_ball⟩
def K : Set X := Metric.closedBall P.x₀ P.r

abbrev μ : Measure X := vol P.O

instance compactSpace : CompactSpace P.K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
instance finite : IsFiniteMeasure P.μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem center : P.x₀ ∈ P.O := Metric.mem_ball_self P.pos
theorem subset : (P.O : Set X) ⊆ P.K := Metric.ball_subset_closedBall
theorem subset_working : (P.O : Set X) ⊆ working S i := P.subset.trans P.inside
theorem closed_target : P.K ⊆ (label S i).target := P.inside.trans (Labels.working_target S i)
theorem subset_target : (P.O : Set X) ⊆ (label S i).target := P.subset.trans P.closed_target
theorem compact : IsCompact P.K := isCompact_closedBall _ _
theorem closure_eq : closure (P.O : Set X) = P.K := closure_ball _ P.pos.ne'

def patch := (label S i).source ∩ label S i ⁻¹' (P.O : Set X)

theorem patch_open : IsOpen P.patch := (label S i).isOpen_inter_preimage P.O.isOpen
theorem patch_source : P.patch ⊆ (label S i).source := inter_subset_left

theorem symm_mem {x : X} (hx : x ∈ P.O) : (label S i).symm x ∈ P.patch :=
  ⟨(label S i).map_target (P.subset_target hx),by
    rwa [mem_preimage,(label S i).right_inv (P.subset_target hx)]⟩

theorem patch_image : label S i '' P.patch = (P.O : Set X) :=
  Subset.antisymm (image_subset_iff.mpr inter_subset_right) fun _ hx =>
    ⟨_,P.symm_mem hx,(label S i).right_inv (P.subset_target hx)⟩

def extend (w : X → ℝ) : Y → ℝ := P.patch.indicator (w ∘ label S i)

theorem extend_on (w : X → ℝ) {y : Y} (hy : y ∈ P.patch) :
    P.extend w y = w (label S i y) := indicator_of_mem hy _

theorem extend_off (w : X → ℝ) {y : Y} (hy : y ∉ P.patch) :
    P.extend w y = 0 := indicator_of_notMem hy _

theorem extend_symm (w : X → ℝ) {x : X} (hx : x ∈ P.O) :
    P.extend w ((label S i).symm x) = w x := by
  rw [P.extend_on w (P.symm_mem hx),(label S i).right_inv (P.subset_target hx)]

theorem extend_supported {w : X → ℝ} {K : Set X}
    (hw : ∀ x ∈ P.O, x ∉ K → w x = 0) :
    Function.support (P.extend w) ⊆ (label S i).symm '' K := by
  intro y hy
  by_cases h : y ∈ P.patch
  · have hm : label S i y ∈ K := by
      by_contra hn
      exact hy ((P.extend_on w h).trans (hw _ h.2 hn))
    exact ⟨_,hm,(label S i).left_inv h.1⟩
  · exact (hy (P.extend_off w h)).elim

def Wsize (w : X → ℝ) (A : X → Slope) (H : X → Hess) :=
  eLpNorm w 4 P.μ + eLpNorm A 4 P.μ + eLpNorm H 4 P.μ

theorem exists_center {x : X} (hx : x ∈ working S i) :
    ∃ B : Ball S i, B.x₀ = x := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((working S i).isOpen.mem_nhds hx)
  exact ⟨⟨x,r,hr,h⟩,rfl⟩

end Ball
end Curvature.Graph.Heights
