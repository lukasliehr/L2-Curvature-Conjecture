import Curvature.Weighted.Elliptic.Conjugation.Expansion
import Curvature.Harmonic.GluedMetric.Charts
import Curvature.Harmonic.MetricChange.Chain
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform neighbourhoods of the cutoff supports

For `st:fm016-3:graph-recovery`, choose a collar for each chart
before the metric. Only the part near the inner boundary of an end
needs to be covered by compact subsets of transition domains.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace CoreAtlas
variable (A : CoreAtlas M) (q : A.Index)

def control : A.Index → Set X :=
  Sum.elim (fun i => (A.ends i).target) (fun _ => Metric.ball 0 2)

theorem control_open : IsOpen (A.control q) := by
  cases q with
  | inl i => exact (A.ends i).open_target
  | inr j => exact Metric.isOpen_ball

theorem control_target : A.control q ⊆ (A.chart q).target := by
  cases q with
  | inl i => exact Subset.rfl
  | inr j =>
    exact (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 3)).trans (A.core_target j).symm.subset

theorem zone_control : A.zone q ⊆ A.control q := by
  cases q with
  | inl i => exact A.image_target _
  | inr j => exact image_subset_iff.mpr fun _ hp => (A.core_support j hp).2

def compactZone := A.zone q ∩ Metric.closedBall 0 (4*A.R₀)

theorem compactZone_compact : IsCompact (A.compactZone q) :=
  (isCompact_closedBall _ _).inter_left (A.closed_image q)

theorem collar_exists :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Metric.cthickening r (A.compactZone q) ⊆ A.control q := by
  obtain ⟨r,hr,h⟩ := (A.compactZone_compact q).exists_cthickening_subset_open
    (A.control_open q) (inter_subset_left.trans (A.zone_control q))
  exact ⟨min r 1,lt_min hr one_pos,min_le_right _ _,
    (Metric.cthickening_mono (min_le_left _ _) _).trans h⟩

def collarRadius := (A.collar_exists q).choose

theorem collar_pos : 0 < A.collarRadius q := (A.collar_exists q).choose_spec.1

theorem collar_le : A.collarRadius q ≤ 1 := (A.collar_exists q).choose_spec.2.1

def near := Metric.thickening (A.collarRadius q) (A.zone q)

def innerPatch := Metric.cthickening (A.collarRadius q) (A.compactZone q) ∩
  Metric.closedBall 0 (2*A.R₀)

theorem innerPatch_compact : IsCompact (A.innerPatch q) :=
  (isCompact_closedBall _ _).inter_left Metric.isClosed_cthickening

theorem innerPatch_target : A.innerPatch q ⊆ (A.chart q).target :=
  inter_subset_left.trans ((A.collar_exists q).choose_spec.2.2.trans (A.control_target q))

theorem near_control {x : X} (hx : x ∈ A.near q) : x ∈ A.control q ∧
    (x ∈ A.innerPatch q ∨ 2*A.R₀ < ‖x‖) := by
  obtain ⟨z,hz,hxz⟩ := Metric.mem_thickening_iff.mp hx
  by_cases hm : z ∈ Metric.closedBall (0:X) (4*A.R₀)
  · have hh := Metric.thickening_subset_cthickening (A.collarRadius q) (A.compactZone q)
      (Metric.mem_thickening_iff.mpr ⟨z,⟨hz,hm⟩,hxz⟩)
    refine ⟨(A.collar_exists q).choose_spec.2.2 hh,?_⟩
    rcases le_or_gt ‖x‖ (2*A.R₀) with h|h
    · exact Or.inl ⟨hh,by rwa [Metric.mem_closedBall,dist_zero_right]⟩
    · exact Or.inr h
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hm
  have he : 2*A.R₀ < ‖x‖ := by
    have H := norm_sub_norm_le z x
    rw [← dist_eq_norm,dist_comm] at H
    linarith [A.collar_le q,A.radius]
  refine ⟨?_,Or.inr he⟩
  cases q with
  | inl i => exact (A.end_mem i).mpr (by linarith [A.radius])
  | inr j =>
    have hv : z ∈ Metric.ball (0:X) 2 := A.zone_control (.inr j) hz
    rw [Metric.mem_ball,dist_zero_right] at hv
    exfalso
    linarith [A.radius]

theorem near_target : A.near q ⊆ (A.chart q).target :=
  fun _ hx => A.control_target q (A.near_control q hx).1

theorem zone_near : A.zone q ⊆ A.near q :=
  fun x hx => Metric.mem_thickening_iff.mpr ⟨x,hx,by rw [dist_self]; exact A.collar_pos q⟩

def transitionPatch (j : Fin A.nc) :=
  A.innerPatch q ∩ (A.chart q).symm ⁻¹' ((A.cores j).symm '' Metric.closedBall 0 1)

theorem transitionPatch_compact (j : Fin A.nc) : IsCompact (A.transitionPatch q j) := by
  letI : CompactSpace (A.innerPatch q) := isCompact_iff_compactSpace.mp (A.innerPatch_compact q)
  have hc := ((A.chart q).continuousOn_symm.mono (A.innerPatch_target q)).restrict
  have ht := ((A.core_ball j (r := 1) (by norm_num)).isClosed.preimage hc).isCompact
  rw [transitionPatch,← Subtype.image_preimage_coe]
  exact ht.image continuous_subtype_val

theorem patch_maps (j : Fin A.nc) {x : X} (hx : x ∈ A.transitionPatch q j) :
    (A.chart q).symm x ∈ (A.cores j).source ∧
      A.cores j ((A.chart q).symm x) ∈ Metric.ball 0 2 := by
  obtain ⟨z,hz,he⟩ := hx.2
  have ht : z ∈ (A.cores j).target := by
    rw [A.core_target j]
    exact Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 3) hz
  rw [← he,(A.cores j).right_inv ht]
  exact ⟨(A.cores j).map_target ht,Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hz⟩

theorem inner_cover (i : Fin A.ne) {x : X} (hx : x ∈ A.innerPatch (.inl i)) :
    ∃ j, x ∈ A.transitionPatch (.inl i) j := by
  have ht : x ∈ (A.ends i).target := A.innerPatch_target _ hx
  have hc : (A.ends i).symm x ∈ Green.endCore A.ends (4*A.R₀) := by
    rw [A.core_on_end i _ ((A.ends i).map_target ht),(A.ends i).right_inv ht]
    have hb := hx.2
    rw [Metric.mem_closedBall,dist_zero_right] at hb
    linarith [A.radius]
  obtain ⟨j,hj,hz⟩ := mem_iUnion.mp (A.cover hc)
  exact ⟨j,hx,A.cores j ((A.ends i).symm x),Metric.ball_subset_closedBall hz,
    (A.cores j).left_inv hj⟩

end CoreAtlas
end Curvature.Weighted.Elliptic
