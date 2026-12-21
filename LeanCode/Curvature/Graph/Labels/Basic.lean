import Curvature.Graph.AEAtlas
import Curvature.Graph.Spaces
import Curvature.WaveAtlas.Collar.Domains

/-!
# The working and enlarged label sets

In `st:fd030-3:labels` and `st:fd030-3:strip` the selection belongs
to the fixed layout, independently of any member. The working patches
are exactly the domains used in the collar cover.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)

abbrev Index := Option ↥S.chosen

def label : Index S → OpenPartialHomeomorph Y X
  | none => E.Φ
  | some i => E.chart i.val

def working : Index S → Weighted.Region
  | none => Weighted.exterior (3*p.R')
  | some _ => ⟨ball 0 p.r,isOpen_ball⟩

def extended : Index S → Weighted.Region
  | none => Weighted.exterior (3*p.R'-1)
  | some _ => ⟨ball 0 (5*p.r/4),isOpen_ball⟩

def weight : Index S → X → ℝ
  | none => Weighted.weight
  | some _ => fun _ => 1

theorem weight_one (i : Index S) (x : X) : 1 ≤ weight S i x := by
  cases i with
  | none => exact Weighted.weight_ge_one x
  | some _ => exact le_rfl

theorem weight_smooth (i : Index S) : ContDiff ℝ ∞ (weight S i) := by
  cases i with
  | none => exact Weighted.weight_smooth
  | some _ => exact contDiff_const

def patch (i : Index S) : Spaces.Patch :=
  ⟨working S i,weight S i,fun x _ => zero_lt_one.trans_le (weight_one S i x),
    (weight_smooth S i).contDiffOn⟩

def larger (i : Index S) : Spaces.Patch :=
  ⟨extended S i,weight S i,fun x _ => zero_lt_one.trans_le (weight_one S i x),
    (weight_smooth S i).contDiffOn⟩

theorem cover : (⋃ i : Index S,
    (label S i).source ∩ label S i ⁻¹' (working S i : Set X)) = univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  have hx : x ∈ E.endPatch (3*p.R') ∪ (⋃ i ∈ S.chosen, E.inner i) :=
    S.cover.symm ▸ mem_univ x
  rcases hx with hx|hx
  · exact ⟨none,hx⟩
  · obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨some ⟨i,hi⟩,hx⟩

theorem working_sub (i : Index S) : (working S i : Set X) ⊆ extended S i := by
  cases i with
  | none => exact fun _ hx => lt_trans (by linarith : 3*p.R'-1 < 3*p.R') hx
  | some _ => exact ball_subset_ball (by linarith [p.r_mem.1])

theorem ball_target (j : ↥S.chosen) :
    closedBall (0:X) (5*p.r/4) ⊆ (label S (some j)).target := by
  rw [label,E.chart_target]
  exact closedBall_subset_ball (by linarith [p.r_mem.1])

theorem compact_ball (j : ↥S.chosen) :
    IsCompact ((label S (some j)).symm '' closedBall (0:X) (5*p.r/4)) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((label S (some j)).continuousOn_symm.mono (ball_target S j))

theorem extended_target (i : Index S) : (extended S i : Set X) ⊆ (label S i).target := by
  cases i with
  | none =>
    rw [label,E.end_target]
    exact fun _ hx => lt_trans (by linarith [p.R_ge,p.end_ge] : p.R < 3*p.R'-1) hx
  | some j => exact ball_subset_closedBall.trans (ball_target S j)

theorem working_target (i : Index S) : (working S i : Set X) ⊆ (label S i).target :=
  (working_sub S i).trans (extended_target S i)

variable [IsManifold I ∞ Y]

theorem label_atlas (i : Index S) : label S i ∈ maximalAtlas I ∞ Y := by
  cases i with
  | none => exact E.end_atlas
  | some j => exact E.chart_atlas j.val

theorem comparison {g : BilinearField I Y} {Λ : ℝ} (h : E.Controlled g Λ) (i : Index S) :
    Green.Comparison g (label S i) (label S i).source Λ := by
  refine ⟨Subset.rfl,h.lower,?_⟩
  rintro _ ⟨x,hx,rfl⟩ v
  have ht := (label S i).map_source hx
  rw [← Harmonic.metric_quadratic]
  cases i with
  | none => exact h.end_comparison ht v
  | some j => exact h.comparison j.val _ ht v

variable [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]

theorem end_weight (D : JacobiData Y) (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    {x : X} (hx : x ∈ extended S none) : D.core.w ((label S none).symm x) = weight S none x := by
  rw [label,← he]
  exact D.core.w_end D.index _ (by
    change 3*p.R'-1 < ‖x‖ at hx
    linarith [p.R_ge,p.end_ge])

end Curvature.Graph.Labels
