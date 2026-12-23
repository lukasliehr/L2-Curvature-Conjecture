import Curvature.Cartan.Slab
import Curvature.Geometry.SlabMetric.Space
import Curvature.Strategy.Framed.Uniform

/-!
# The leaves of a uniform normal product

For `st:fd149-2:slab`. The full levels of the time function on `[0,S] × ℝ³` are complete and
maximal, the lapse tends to one along each of them, and each of them is a Cauchy surface.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse.UniformProduct

open Angular (Space)
open Bel (ChartPoint ChartSpace)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open ReferenceCut
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] leafCharts leafManifold

local notation "A" => NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

variable {S Λ : ℝ} (D : UniformProduct S Λ)

include D in
theorem comparison_pos : 0 < Λ := zero_lt_one.trans_le D.one

/-- The manifold `[0,S] × ℝ³` with the full levels of the time function. -/
theorem space : Temporal.Space A D.field D.times (cutClock D.times) := D.slabMetric.space

/-- The slices are complete by comparison with the Euclidean metric. -/
theorem slice_complete (r : D.times) : (D.temporal.slice_metric r).LengthComplete := by
  have hz (x : Space) : ((r:ℝ),x) ∈ slab S := incl_mem (r,x)
  refine (D.temporal.slice_metric r).lengthComplete_iff.mpr
    ((D.temporal.slice_metric r).metric_comparison (inv_pos.mpr D.comparison_pos)
      ((inv_le_one_of_one_le₀ D.one).trans D.one) fun x v => ?_).2.1
  rw [D.slice_metric]
  exact D.comparison _ (hz x) v

theorem leaf_complete (r : D.times) : (D.space.slab.slice_metric r).LengthComplete := by
  refine (IsometricPullback.complete_iff (leafDiffeo r) (D.space.slab.slice_metric r)
    (D.temporal.slice_metric r) ?_).mpr (D.slice_complete r)
  have he : slice r ∘ leafDiffeo r = inclusion D.times (cutClock D.times) r :=
    funext fun q => Prod.ext (Subtype.ext q.property.symm) rfl
  rw [← he]
  funext p
  ext u v
  rw [inducedField_apply,inducedField_apply,inducedField_apply,
    mfderiv_comp _ ((D.temporal.smooth r).mdifferentiable (by simp) _)
      ((leafDiffeo r).mdifferentiable (by simp) _)]
  rfl

theorem leaf_maximal (r : D.times) (p : Leaf D.times (cutClock D.times) r) :
    Initial.trace (D.space.slab.slice_metric r) (D.space.spacelike r).k p = 0 :=
  Cartan.ReferenceSlab.trace_zero (C := D.setting) (ProductSlab.product_level r) p

/-- The lapse tends to one along every level. -/
theorem leaf_lapse (r : D.times) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Leaf D.times (cutClock D.times) r), IsCompact K ∧
      ∀ p ∉ K, |Curvature.lapse A D.field (cutClock D.times) p.val - 1| < ε := by
  have h := (Metric.tendsto_nhds.mp (D.limit r r.property)) ε hε
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp h
  refine ⟨(leafHomeo r).symm '' K,hK.image (leafHomeo r).symm.continuous,fun p hp => ?_⟩
  have hq : leafHomeo r p ∈ Kᶜ := fun hq => hp ⟨_,hq,(leafHomeo r).symm_apply_apply p⟩
  have hi : incl p.val = ((r:ℝ),leafHomeo r p) := Prod.ext p.property rfl
  rw [D.lapse_eq,hi]
  exact hs hq

/-- Every level is met exactly once by each inextendible causal curve. -/
theorem cauchy (r : D.times) : Causal.Cauchy A D.field (normal A D.field (cutClock D.times))
    ((A).boundary (D.times × Space)) (cutClock D.times) r.val :=
  D.slabMetric.cauchy D.comparison_pos zero_le_one (fun p hp => (D.lapse p hp).2)
    (fun p hp v => (D.comparison p hp v).1) rfl r

end Curvature.Optical.Lapse.UniformProduct
