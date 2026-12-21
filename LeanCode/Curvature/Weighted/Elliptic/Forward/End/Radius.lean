import Curvature.Weighted.Elliptic.Geometry

/-!
# The inner radius of an end partition support

For Theorem 16.25 (`sc:weighted-elliptic:scalar-critical`), the closed
coordinate support contains the sphere at twice the atlas radius.
Its minimum radius inside that closed ball is attained and is strictly
larger than the atlas radius. No coefficient enters the choice.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.CoreAtlas

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (A : CoreAtlas M) (i : Fin A.ne)

def rim := A.ends i '' tsupport (A.ζ (.inl i)) ∩ Metric.closedBall 0 (2*A.R₀)

theorem outer_subset : (Metric.ball (0:X) (2*A.R₀))ᶜ ⊆ A.ends i '' tsupport (A.ζ (.inl i)) := by
  rw [← interior_closedBall' (0:X) (2*A.R₀),← closure_compl]
  refine closure_minimal ?_ (A.closed_image (.inl i))
  intro x hx
  have hx' : 2*A.R₀ < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  have ht := (A.end_mem i).mpr ((by linarith [A.radius] : A.R₀ < 2*A.R₀).trans hx')
  refine ⟨(A.ends i).symm x,subset_tsupport _ ?_,(A.ends i).right_inv ht⟩
  have he : (A.ends i).symm x ∈ Green.endTail (A.ends i) (2*A.R₀) := by
    refine ⟨(A.ends i).map_target ht,?_⟩
    rwa [mem_preimage,(A.ends i).right_inv ht]
  exact (A.plateau i _ he).trans_ne one_ne_zero

theorem rim_nonempty : (A.rim i).Nonempty := by
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:X))).mpr
    (by linarith [A.radius] : 0 ≤ 2*A.R₀)
  exact ⟨x,A.outer_subset i (by simp [Metric.mem_ball,Metric.mem_sphere.mp hx]),
    Metric.sphere_subset_closedBall hx⟩

theorem rim_compact : IsCompact (A.rim i) :=
  (isCompact_closedBall _ _).inter_left (A.closed_image (.inl i))

def minimumPoint : X :=
  (A.rim_compact i |>.exists_isMinOn (A.rim_nonempty i) continuous_norm.continuousOn).choose

theorem minimum_spec :
    A.minimumPoint i ∈ A.rim i ∧ IsMinOn norm (A.rim i) (A.minimumPoint i) :=
  (A.rim_compact i |>.exists_isMinOn (A.rim_nonempty i) continuous_norm.continuousOn).choose_spec

def innerRadius : ℝ := (A.R₀ + ‖A.minimumPoint i‖)/2

theorem minimum_bounds :
    A.R₀ < ‖A.minimumPoint i‖ ∧ ‖A.minimumPoint i‖ ≤ 2*A.R₀ := by
  obtain ⟨h,h'⟩ := (A.minimum_spec i).1
  exact ⟨(A.end_mem i).mp (A.image_target (.inl i) h),by simpa [Metric.mem_closedBall] using h'⟩

theorem innerRadius_mem : A.innerRadius i ∈ Ioo A.R₀ (2*A.R₀) := by
  obtain ⟨h₁,h₂⟩ := A.minimum_bounds i
  unfold innerRadius
  constructor <;> linarith [A.radius]

theorem innerRadius_support : A.ends i '' tsupport (A.ζ (.inl i)) ⊆ exterior (A.innerRadius i) := by
  intro x hx
  have ht : A.innerRadius i < ‖A.minimumPoint i‖ := by
    unfold innerRadius; linarith [(A.minimum_bounds i).1]
  rcases le_or_gt ‖x‖ (2*A.R₀) with h|h
  · exact ht.trans_le ((A.minimum_spec i).2 (show x ∈ A.rim i from
      ⟨hx,by simpa [Metric.mem_closedBall] using h⟩))
  · exact (A.innerRadius_mem i).2.trans h

end Curvature.Weighted.Elliptic.CoreAtlas
